module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology
open scoped NNReal

open MeasureTheory

/-- Choose a parameter for which no zero has vanishing derivative. Uniform
separation in the parameter suffices. No joint differentiability is needed. -/
theorem regular_parameter {I : Set ℝ} {D : ℝ → ℝ → ℝ} {K e : ℝ}
    (he : 0 < e) (hK : 0 < K)
    (hsep : ∀ a ∈ Ioo 0 e, ∀ b ∈ Ioo 0 e, ∀ x ∈ I,
      K * |a-b| ≤ |D a x-D b x|) :
    ∃ a ∈ Ioo 0 e, ∀ x ∈ I, D a x = 0 → ¬ HasDerivAt (D a) 0 x := by
  classical
  let S := {x ∈ I | ∃ a ∈ Ioo 0 e, D a x = 0 ∧ HasDerivAt (D a) 0 x}
  let f := fun x => if h : x ∈ S then h.2.choose else 0
  have hf {x} (hx : x ∈ S) :
      f x ∈ Ioo 0 e ∧ D (f x) x = 0 ∧ HasDerivAt (D (f x)) 0 x := by
    rw [show f x = hx.2.choose from dite_eq_left hx]
    exact hx.2.choose_spec
  have hd (x : ℝ) (hx : x ∈ S) : HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) S x := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hh := (hf hx).2.2.isLittleO.bound (mul_pos hK hc)
    filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with y hy hl
    simp only [Real.norm_eq_abs, zero_apply, sub_zero]
    simp only [Real.norm_eq_abs, (hf hx).2.1, smul_zero, sub_zero] at hl
    have h := hsep _ (hf hy).1 _ (hf hx).1 y hy.1
    rw [(hf hy).2.1, zero_sub, abs_neg] at h
    rw [mul_assoc] at hl
    exact (mul_le_mul_iff_right₀ hK).mp (h.trans hl)
  have hn : volume (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hd (by simp)
  by_contra! hh
  have hs : Ioo 0 e ⊆ f '' S := by
    intro a ha
    obtain ⟨x,hx,h0,hd'⟩ := hh a ha
    have hx' : x ∈ S := ⟨hx,a,ha,h0,hd'⟩
    refine ⟨x,hx',?_⟩
    have h := hsep _ (hf hx').1 a ha x hx
    rw [(hf hx').2.1,h0,sub_self,abs_zero] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hK) (abs_nonneg _)))
  have hpos := isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr he)
  exact (not_le_of_gt hpos) ((measure_mono hs).trans_eq hn)

end Thirteen.Robust
