module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology
open scoped NNReal

private def fence (a p k t : ℝ) : ℝ := (a+p*t)*Real.exp (k*t)
private def fence' (a p k t : ℝ) : ℝ := p*Real.exp (k*t) + k*fence a p k t

private theorem fence_deriv (a p k t : ℝ) :
    HasDerivAt (fence a p k) (fence' a p k t) t := by
  refine ((((hasDerivAt_id' t).const_mul p).const_add a).fun_mul
    (((hasDerivAt_id' t).const_mul k).exp)).congr_deriv ?_
  dsimp [fence',fence]
  ring

/-- Uniform two-sided sensitivity to the initial position and a constant drift. -/
theorem sensitivity {D E : ℝ → ℝ} {T K p : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p)
    (h0 : 0 ≤ D 0) (hpos : 0 < p ∨ 0 < D 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt D (E t) t)
    (hl : ∀ t ∈ Icc 0 T, |E t - p| ≤ K * |D t|) :
    ∀ t ∈ Icc 0 T,
      (D 0 + p/2*t)*Real.exp (-(K+1)*t) ≤ D t ∧
      D t ≤ (D 0 + 2*p*t)*Real.exp ((K+1)*t) := by
  let l := fence (D 0) (p/2) (-(K+1))
  let u := fence (D 0) (2*p) (K+1)
  have lc (t : ℝ) := fence_deriv (D 0) (p/2) (-(K+1)) t
  have uc (t : ℝ) := fence_deriv (D 0) (2*p) (K+1) t
  have hL : ∀ ⦃t⦄, t ∈ Icc 0 T → l t ≤ D t := by
    apply image_le_of_deriv_right_lt_deriv_boundary'
      (fun t _ => (lc t).continuousAt.continuousWithinAt)
      (fun t _ => (lc t).hasDerivWithinAt) (by simp [fence])
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    intro t ht he
    have ht' := ht.1
    have hn : 0 ≤ l t := by unfold l fence; positivity
    have hlt : 0 < p/2+l t := by
      rcases hpos with h | h
      · positivity
      · unfold l fence; positivity
    have he' : Real.exp (-(K+1)*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1)
    have hle := (abs_le.mp (hl t (Ico_subset_Icc_self ht))).1
    change l t = D t at he
    rw [← he,abs_of_nonneg hn] at hle
    change p/2*Real.exp (-(K+1)*t) + -(K+1)*l t < E t
    linarith only [hle,hlt,mul_le_mul_of_nonneg_left he' (show 0 ≤ p/2 by positivity)]
  have hU : ∀ ⦃t⦄, t ∈ Icc 0 T → D t ≤ u t := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [fence]) uc
    intro t ht he
    have ht' := ht.1
    have hn : 0 ≤ u t := by unfold u fence; positivity
    have hlt : 0 < p+u t := by
      rcases hpos with h | h
      · positivity
      · unfold u fence; positivity
    have he' : 1 ≤ Real.exp ((K+1)*t) := Real.one_le_exp (by positivity)
    have hle := (abs_le.mp (hl t (Ico_subset_Icc_self ht))).2
    change D t = u t at he
    rw [he,abs_of_nonneg hn] at hle
    change E t < 2*p*Real.exp ((K+1)*t) + (K+1)*u t
    linarith only [hle,hlt,mul_le_mul_of_nonneg_left he' (show 0 ≤ 2*p by positivity)]
  exact fun t ht => ⟨hL ht, hU ht⟩

end Thirteen.Robust
