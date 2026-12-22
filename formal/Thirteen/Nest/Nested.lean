module

public import Thirteen.Nest.Statement
public import Thirteen.Nest.Signals
public import Sextic.Nested

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

private theorem point_zero : point 0 = 0 := by
  funext i
  fin_cases i <;> rfl

theorem origin_inside {f : Polynomial ℝ} {C : Set Plane} {r : ℝ}
    (hf : f.eval 0 = 0) (hc : PeriodicOrbit (classicalField f) C)
    (hr : C ∩ (point '' Iio 0) = {point r}) (ht : velocity (classicalField f) (point r) 0 ≠ 0) :
    0 ∈ Inside C ∧ connectedComponentIn Cᶜ 0 = Inside C := by
  have h0 : point 0 ∉ C := by
    intro h
    apply hc.velocity_ne_zero h
    rw [field_eval,point_zero]
    funext i
    fin_cases i <;> simp [rhs,hf]
  obtain ⟨s,hrs,hs⟩ := exists_between (Nesting.hit_data hr).2
  have hi := ray_inside hc hr ht hrs hs
  have hsub : point '' Icc s 0 ⊆ Cᶜ := by
    rintro _ ⟨u,hu,rfl⟩ huC
    rcases hu.2.eq_or_lt with rfl | hu'
    · exact h0 huC
    · exact (hrs.trans_le hu.1).ne' (Nesting.only_hit hr hu' huC)
  have hcon : IsPreconnected (point '' Icc s 0) :=
    isPreconnected_Icc.image point continuous_point.continuousOn
  have hcc : point 0 ∈ connectedComponentIn Cᶜ (point s) :=
    hcon.subset_connectedComponentIn ⟨s,⟨le_rfl,hs.le⟩,rfl⟩ hsub ⟨0,⟨hs.le,le_rfl⟩,rfl⟩
  rw [inside_eq hc hr hi,point_zero] at hcc
  exact ⟨hcc,inside_eq hc hr hcc⟩

theorem Signals.nest {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) (hf : f.eval 0 = 0) :
    ∃ y : Fin R → ℝ, ∃ C : Fin R → Set Plane, Function.Injective C ∧ Nested C ∧
      ∀ i, y i ∈ Ioo a b ∧ point (y i) ∈ C i ∧
        returnMap (classicalField f) 0 (y i) = y i ∧ IsolatedCycle f (C i) := by
  obtain ⟨y,C,hm,hj,hy⟩ := ordered_fixed_returns h.hits h.monotone x h.ordered h.interval h.signs
  have hc i := (hy i).2.2.1.1
  have hr i := (hy i).2.2.2
  have ht i : velocity (classicalField f) (point (y i)) 0 ≠ 0 := by
    obtain ⟨_,_,_,hh⟩ := h.hits _ (Ioo_subset_Icc_self (hy i).1)
    exact hh.transverse
  have hn : Nested C :=
    ⟨fun i => origin_inside hf (hc i) (hr i) (ht i),
      fun i j hij => nested_pair (hc i) (hc j) (hj.ne hij.ne) (hr i) (hr j) (ht i) (ht j) (hm hij)⟩
  exact ⟨y,C,hj,hn,fun i => ⟨(hy i).1,(Nesting.hit_data (hr i)).1,(hy i).2.1,
    (cycle_eval _ _).mp (hy i).2.2.1⟩⟩

theorem paired_nested {F : Polynomial ℝ} {μ : ℝ} {d R : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hp : Paired F μ R) : ManyNested d R := by
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  obtain ⟨_,C,hi,hC,hf⟩ := h.nest (normalized_zero F μ w)
  exact ⟨_,hm,he,normalized_zero F μ w,C,hi,fun i => (hf i).2.2.2,hC⟩

end Thirteen.Classic
