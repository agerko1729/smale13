module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

structure IntervalInverse (a b : ℝ) (f g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Icc (f a) (f b))
  mono : StrictMonoOn g (Icc (f a) (f b))
  maps : MapsTo g (Icc (f a) (f b)) (Icc a b)
  right : ∀ y ∈ Icc (f a) (f b), f (g y) = y
  left : ∀ x ∈ Icc a b, g (f x) = x

theorem interval_inverse {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ g, IntervalInverse a b f g := by
  classical
  let I := Icc a b
  let J := Icc (f a) (f b)
  have he : f '' I = J := hc.image_Icc_of_monotoneOn hab hm.monotoneOn
  let e : I ≃o J := (hm.orderIso f I).trans (Set.orderIsoOfEq _ _ he)
  let g := fun y => if h : y ∈ J then (e.symm ⟨y,h⟩ : ℝ) else 0
  have hg {y} (hy : y ∈ J) : g y = (e.symm ⟨y,hy⟩ : ℝ) := dite_eq_left hy
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have h : J.domRestrict g = fun y => (e.symm y : ℝ) := by
      funext y
      exact hg y.property
    change Continuous (J.domRestrict g)
    rw [h]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro y hy z hz hyz
    rw [hg hy,hg hz]
    exact e.symm.strictMono (show (⟨y,hy⟩ : J) < ⟨z,hz⟩ from hyz)
  · intro y hy
    rw [hg hy]
    exact (e.symm ⟨y,hy⟩).property
  · intro y hy
    rw [hg hy]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  · intro x hx
    rw [hg (show f x ∈ J from (e ⟨x,hx⟩).property)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

namespace IntervalInverse
variable {a b x d : ℝ} {f g : ℝ → ℝ} (h : IntervalInverse a b f g)

include h

theorem interior (hab : a ≤ b) (hx : x ∈ Ioo (f a) (f b)) : g x ∈ Ioo a b := by
  have hr := Ioo_subset_Icc_self hx
  have hab' := hr.1.trans hr.2
  have hl := h.mono ⟨le_rfl,hab'⟩ hr hx.1
  have hu := h.mono hr ⟨hab',le_rfl⟩ hx.2
  rw [h.left _ ⟨le_rfl,hab⟩] at hl
  rw [h.left _ ⟨hab,le_rfl⟩] at hu
  exact ⟨hl,hu⟩

theorem deriv (hx : x ∈ Ioo (f a) (f b)) (hd : HasDerivAt f d (g x)) (hn : d ≠ 0) :
    HasDerivAt g d⁻¹ x := by
  have hs := Icc_mem_nhds hx.1 hx.2
  apply HasDerivAt.of_local_left_inverse (h.cont.continuousAt hs) hd hn
  filter_upwards [hs] with y hy
  exact h.right y hy
end IntervalInverse


end Thirteen.Classic
