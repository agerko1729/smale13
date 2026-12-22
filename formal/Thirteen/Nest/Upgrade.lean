module

public import Thirteen.Nest.Nested
public import Thirteen.Nest.Strip

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

theorem first_eval {f : Polynomial ℝ} {r s T : ℝ} {z : ℝ → Plane}
    (h : StrictHit (classicalField f) 0 r s T z) : FirstReturn f r s := by
  refine ⟨h.incoming,h.outgoing,?_,?_,T,z,h.positive,h.start,h.finish,?_,h.clearance⟩
  · rw [← field_eval]
    exact h.transverse
  · rw [← field_eval]
    exact h.finalTransverse
  · intro t ht
    rw [← field_eval]
    exact h.ode t ht

/-- A first-return map with regular fixed points supplies the multiplier
and an open interval of genuine transverse first returns. -/
theorem Signals.hyperbolic {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) (hf : f.eval 0 = 0)
    (hreg : ∀ y ∈ Ioo a b, returnMap (classicalField f) 0 y = y →
      0 < deriv (returnMap (classicalField f) 0) y ∧ deriv (returnMap (classicalField f) 0) y ≠ 1) :
    ∃ C : Fin R → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C := by
  obtain ⟨y,C,hi,hn,hC⟩ := h.nest hf
  refine ⟨C,hi,fun i => ?_,hn⟩
  obtain ⟨hy,hm,he,hiso⟩ := hC i
  obtain ⟨hp,hne⟩ := hreg _ hy he
  obtain ⟨_,_,_,hh⟩ := h.hits _ (Ioo_subset_Icc_self hy)
  refine ⟨hiso,y i,returnMap (classicalField f) 0,_,hm,he,hp,hne,
    (analyticReturn hh).differentiableAt.hasDerivAt,?_⟩
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with u hu
  obtain ⟨_,_,_,hu'⟩ := h.hits u hu
  rw [returnMap_eq hu'.toHit]
  exact first_eval hu'

structure RegularSignals (f : Polynomial ℝ) {R : ℕ} (a b : ℝ) (x : Fin (R+1) → ℝ) : Prop
    extends Signals f a b x where
  slope : ∀ y ∈ Icc a b, 0 < deriv (returnMap (classicalField f) 0) y
  simple : ∀ y ∈ Icc a b, returnMap (classicalField f) 0 y = y →
    deriv (returnMap (classicalField f) 0) y ≠ 1

theorem RegularSignals.cycles {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : RegularSignals f a b x) (hf : f.eval 0 = 0) :
    ∃ C : Fin R → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C :=
  h.toSignals.hyperbolic hf fun y hy he =>
    ⟨h.slope y (Ioo_subset_Icc_self hy),h.simple y (Ioo_subset_Icc_self hy) he⟩

/-- Convert a sign-alternating interval of Liénard first returns to an
interval with only hyperbolic periodic orbits, using a linear tilt. -/
theorem Signals.choose_regular {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x)
    (hpos : ∀ {p r s T : ℝ} {z : ℝ → Plane}, StrictHit (drifting f p) 0 r s T z →
      0 < deriv (ret f p) r ∧ 0 < deriv (fun w => ret f w r) p) :
    ∃ p : ℝ, 0 < p ∧ RegularSignals (shifted f p) a b x := by
  obtain ⟨e,he,hgood⟩ := h.persist
  have hab : a ≤ b := (h.interval 0).1.trans (h.interval 0).2
  have hs (p : ℝ) (hp : p ∈ Icc 0 e) (y : ℝ) (hy : y ∈ Icc a b) :
      ContDiffAt ℝ ⊤ (Function.uncurry (ret f)) (p,y) := by
    obtain ⟨t,z,hh⟩ := (hgood p hp).1 y hy
    exact (StrictHit.stable (drift_local f) hh).1
  have ht (p : ℝ) (hp : p ∈ Icc 0 e) (y : ℝ) (hy : y ∈ Icc a b) :
      0 < deriv (ret f p) y ∧ 0 < deriv (fun w => ret f w y) p := by
    obtain ⟨t,z,hh⟩ := (hgood p hp).1 y hy
    exact hpos hh
  obtain ⟨p,hp,hr⟩ := simple_fixed_strip hab he hs (fun p hp y hy => (ht p hp y hy).2)
  have hp' : p ∈ Icc 0 e := Ioo_subset_Icc_self hp
  have hmono : MonotoneOn (ret f p) (Icc a b) := by
    have hc (y : ℝ) (hy : y ∈ Icc a b) : AnalyticAt ℝ (ret f p) y := by
      obtain ⟨t,z,hh⟩ := (hgood p hp').1 y hy
      exact analyticReturn hh
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hc y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hc y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (ht p hp' y (interior_subset hy)).1.le)
  have h' : Signals (shifted f p) a b x :=
    ⟨fun y hy => ⟨ret f p y,(hgood p hp').1 y hy⟩,hmono,h.ordered,h.interval,(hgood p hp').2⟩
  exact ⟨p,hp.1,h',fun y hy => (ht p hp' y hy).1,hr⟩

theorem Signals.upgrade {f : Polynomial ℝ} {d R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) (hm : f.Monic) (hd : f.natDegree = d) (hf : f.eval 0 = 0) (hn : 1 < d)
    (hpos : ∀ {p r s T : ℝ} {z : ℝ → Plane}, StrictHit (drifting f p) 0 r s T z →
      0 < deriv (ret f p) r ∧ 0 < deriv (fun w => ret f w r) p) : ManyNestedHyperbolic d R := by
  obtain ⟨p,_,hr⟩ := h.choose_regular hpos
  obtain ⟨hm',hd',hf'⟩ := shifted_data hm hd hf hn p
  exact ⟨_,hm',hd',hf',hr.cycles hf'⟩

end Thirteen.Classic
