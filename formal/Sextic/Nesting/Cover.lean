module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, Hilbert16/Crossing/Cover.lean. -/

/-! The real line covers the real additive circle. -/

open Set Filter Topology AddSubgroup
noncomputable section
namespace Hilbert16.Crossing

variable (r : ℝ) [Fact (0 < r)]

private def rep (a : ℝ) (x : AddCircle r) : ℝ := AddCircle.equivIco r a x

private lemma rep_coe (a : ℝ) (x : AddCircle r) : (rep r a x : AddCircle r) = x :=
  (AddCircle.equivIco r a).symm_apply_apply x

private lemma rep_cont (a : ℝ) {x : AddCircle r} (hx : x ≠ (a : AddCircle r)) :
    ContinuousAt (rep r a) x :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco r a hx)

private def sheet (a t : ℝ) : zmultiples r :=
  ⟨t - rep r a t, (QuotientAddGroup.eq_zero_iff _).mp (by
    rw [AddCircle.coe_sub, rep_coe, sub_self])⟩

private def chart (a : ℝ) : Bundle.Trivialization (zmultiples r) ((↑) : ℝ → AddCircle r) where
  toFun t := (t, sheet r a t)
  invFun z := rep r a z.1 + z.2
  baseSet := {(a : AddCircle r)}ᶜ
  source := ((↑) : ℝ → AddCircle r) ⁻¹' {(a : AddCircle r)}ᶜ
  target := {(a : AddCircle r)}ᶜ ×ˢ univ
  open_baseSet := isOpen_compl_singleton
  open_source := isOpen_compl_singleton.preimage (AddCircle.continuous_mk' r)
  open_target := isOpen_compl_singleton.prod isOpen_univ
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl
  map_source' := fun _ h => ⟨h, mem_univ _⟩
  map_target' := by
    rintro ⟨x, t⟩ ⟨hx, _⟩
    change ((rep r a x + t.val : ℝ) : AddCircle r) ≠ a
    rwa [AddCircle.coe_add, rep_coe, (QuotientAddGroup.eq_zero_iff _).mpr t.2, add_zero]
  left_inv' := by
    intro t _
    simp [sheet]
  right_inv' := by
    rintro ⟨x,t⟩ _
    have he : ((rep r a x + t.val : ℝ) : AddCircle r) = x := by
      rw [AddCircle.coe_add, rep_coe, (QuotientAddGroup.eq_zero_iff _).mpr t.2, add_zero]
    refine Prod.ext he (Subtype.ext ?_)
    simp [sheet, he]
  continuousOn_toFun := by
    intro t ht
    have hc : ContinuousAt ((↑) : ℝ → AddCircle r) t := (AddCircle.continuous_mk' r).continuousAt
    have hs : ContinuousAt (sheet r a) t :=
      tendsto_subtype_rng.mpr (continuousAt_id.sub ((rep_cont r a ht).comp hc))
    exact (hc.prodMk hs).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (((rep_cont r a hz.1).comp continuousAt_fst).add
      (continuousAt_subtype_val.comp continuousAt_snd)).continuousWithinAt

lemma covering : IsCoveringMap ((↑) : ℝ → AddCircle r) := by
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hr : 0 < r := Fact.out
  let a := t - r / 2
  have ht : t ∈ Ioo a (a + r) := by dsimp [a]; constructor <;> linarith
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := zmultiples r)
    (IsEvenlyCovered.of_trivialization (t := chart r a)
      ((AddCircle.openPartialHomeomorphCoe r a).map_source ht))

end Hilbert16.Crossing
