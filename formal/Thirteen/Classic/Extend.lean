module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- Extend an arc linearly outside its interval if the derivative extends
continuously to the endpoints. -/
theorem extend_arc {g d : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hc : ContinuousOn g (Icc 0 S)) (hc' : ContinuousOn d (Icc 0 S))
    (hd : ∀ t ∈ Ioo 0 S, HasDerivAt g (d t) t) :
    ∃ z, EqOn z g (Icc 0 S) ∧ ∀ t ∈ Icc 0 S, HasDerivAt z (d t) t := by
  let left := fun t => g 0 + t*d 0
  let right := fun t => g S + (t-S)*d S
  let z := fun t => if t < 0 then left t else if S < t then right t else g t
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have h1 : S ∈ Icc 0 S := ⟨hS.le,le_rfl⟩
  have he : EqOn z g (Icc 0 S) := by
    intro t ht
    simp only [z,ite_eq_right (not_lt.mpr ht.1),ite_eq_right (not_lt.mpr ht.2)]
  have hl : EqOn z left (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl | h
    · simp [he h0,left]
    · exact ite_eq_left h
  have hr : EqOn z right (Ici S) := by
    intro t ht
    rcases (show S ≤ t from ht).eq_or_lt with rfl | h
    · simp [he h1,right]
    · simp only [z,ite_eq_right (not_lt.mpr (hS.trans h).le),ite_eq_left h]
  have hdiff : DifferentiableOn ℝ g (Ioo 0 S) := fun t ht =>
    (hd t ht).differentiableAt.differentiableWithinAt
  have hlim (t : ℝ) (ht : t ∈ Icc 0 S) (l : Filter ℝ) (hl' : l ≤ 𝓝 t)
      (hi : Ioo 0 S ∈ l) : Tendsto (deriv g) l (𝓝 (d t)) := by
    have hh : l ≤ 𝓝[Ioo 0 S] t := le_inf hl' (le_principal_iff.mpr hi)
    apply (((hc' t ht).mono Ioo_subset_Icc_self).mono_left hh).congr'
    filter_upwards [hi] with u hu
    exact (hd u hu).deriv.symm
  refine ⟨z,he,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · have hh := hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hc 0 h0).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hS)
      (hlim 0 h0 _ nhdsWithin_le_nhds (Ioo_mem_nhdsGT hS))
    have hi := (hh.mono Icc_subset_Ici_self).congr_of_mem he h0
    have ha : HasDerivAt left (d 0) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const (d 0)).const_add (g 0)
    apply ((ha.hasDerivWithinAt.congr_of_mem hl le_rfl).union hi).hasDerivAt
    filter_upwards [gt_mem_nhds hS] with u hu
    rcases le_total u 0 with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,hu.le⟩
  rcases ht.2.eq_or_lt with h | hrt
  · subst t
    have hh := hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hc S h1).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hS)
      (hlim S h1 _ nhdsWithin_le_nhds (Ioo_mem_nhdsLT hS))
    have hi := (hh.mono Icc_subset_Iic_self).congr_of_mem he h1
    have ha : HasDerivAt right (d S) S := by
      simpa only [one_mul] using (((hasDerivAt_id' S).sub_const S).mul_const (d S)).const_add (g S)
    apply ((ha.hasDerivWithinAt.congr_of_mem hr le_rfl).union hi).hasDerivAt
    filter_upwards [lt_mem_nhds hS] with u hu
    rcases le_total S u with h|h
    · exact Or.inl h
    · exact Or.inr ⟨hu.le,h⟩
  apply (hd t ⟨hlt,hrt⟩).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hlt hrt] with u hu
  exact he hu

end Thirteen.Classic
