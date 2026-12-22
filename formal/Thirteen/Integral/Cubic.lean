module

public import Thirteen.Nest.Nearby

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

theorem Signals.persist_cubic {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) :
    ∃ e : ℝ, 0 < e ∧ ∀ p ∈ Icc 0 e,
      (∀ y ∈ Icc a b, ∃ t z, StrictHit (tilting f 3 p) 0 y (tiltedRet f 3 p y) t z) ∧
      Alternates (fun i => tiltedRet f 3 p (x i) - x i) := by
  have hit (y : ℝ) (hy : y ∈ Icc a b) :
      ∃ s t z, StrictHit (tilting f 3 0) 0 y s t z := by
    rw [tilting,tiltAt_zero]
    exact h.hits y hy
  have near : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ y ∈ Icc a b,
      ∃ t z, StrictHit (tilting f 3 p) 0 y (tiltedRet f 3 p y) t z := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨_,_,_,hh⟩ := hit _ hy
    exact (StrictHit.stable (tilt_local f 3) hh).2
  let u := fun i p => tiltedRet f 3 p (x i) - x i
  have hc (i : Fin (R+1)) : ContinuousAt (u i) 0 := by
    obtain ⟨_,_,_,hh⟩ := hit _ (h.interval i)
    have hP := (StrictHit.stable (tilt_local f 3) hh).1.continuousAt
    exact (hP.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).sub continuousAt_const
  have sign : ∀ᶠ p in 𝓝 (0 : ℝ), Alternates (fun i => u i p) := by
    apply eventually_all.mpr
    intro i
    have hs : u i.castSucc 0 * u i.succ 0 < 0 := by
      simpa only [u,tiltedRet,tilting,tiltAt_zero] using h.signs i
    exact ((hc _).mul (hc _)).eventually (gt_mem_nhds hs)
  obtain ⟨c,d,ht,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near.and sign)
  obtain ⟨e,he,he'⟩ := exists_between ht.2
  exact ⟨e,he,fun _ hu => hh ⟨ht.1.trans_le hu.1,hu.2.trans_lt he'⟩⟩

/-- Convert a sign-alternating interval of Liénard first returns to an
interval with only hyperbolic periodic orbits, using a cubic tilt. -/
theorem Signals.choose_cubic {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x)
    (hpos : ∀ {p r s T : ℝ} {z : ℝ → Plane}, StrictHit (tilting f 3 p) 0 r s T z →
      0 < deriv (tiltedRet f 3 p) r ∧ 0 < deriv (fun w => tiltedRet f 3 w r) p) :
    ∃ p : ℝ, 0 < p ∧ RegularSignals (tiltAt f 3 p) a b x := by
  obtain ⟨e,he,hgood⟩ := h.persist_cubic
  have hab : a ≤ b := (h.interval 0).1.trans (h.interval 0).2
  have hs (p : ℝ) (hp : p ∈ Icc 0 e) (y : ℝ) (hy : y ∈ Icc a b) :
      ContDiffAt ℝ ⊤ (Function.uncurry (tiltedRet f 3)) (p,y) := by
    obtain ⟨t,z,hh⟩ := (hgood p hp).1 y hy
    exact (StrictHit.stable (tilt_local f 3) hh).1
  have ht (p : ℝ) (hp : p ∈ Icc 0 e) (y : ℝ) (hy : y ∈ Icc a b) :
      0 < deriv (tiltedRet f 3 p) y ∧ 0 < deriv (fun w => tiltedRet f 3 w y) p := by
    obtain ⟨t,z,hh⟩ := (hgood p hp).1 y hy
    exact hpos hh
  obtain ⟨p,hp,hr⟩ := simple_fixed_strip hab he hs (fun p hp y hy => (ht p hp y hy).2)
  have hp' : p ∈ Icc 0 e := Ioo_subset_Icc_self hp
  have hmono : MonotoneOn (tiltedRet f 3 p) (Icc a b) := by
    have hc (y : ℝ) (hy : y ∈ Icc a b) : AnalyticAt ℝ (tiltedRet f 3 p) y := by
      obtain ⟨t,z,hh⟩ := (hgood p hp').1 y hy
      exact analyticReturn hh
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hc y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hc y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (ht p hp' y (interior_subset hy)).1.le)
  have h' : Signals (tiltAt f 3 p) a b x :=
    ⟨fun y hy => ⟨tiltedRet f 3 p y,(hgood p hp').1 y hy⟩,hmono,h.ordered,h.interval,(hgood p hp').2⟩
  exact ⟨p,hp.1,h',fun y hy => (ht p hp' y hy).1,hr⟩


end Thirteen.Classic
