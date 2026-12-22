module

public import Thirteen.Forcing
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology NNReal

/-- A local derivative bound in a moving clock gives a global estimate
    on one slot. Only the total clock mass enters the amplification. -/
theorem barrier {D E P Q : ℝ → ℝ} {e d K : ℝ}
    (he : 0 < e) (hK : 0 ≤ K)
    (hD : ∀ t ∈ Icc 0 1, HasDerivAt D (E t) t)
    (hP : ∀ t ∈ Icc 0 1, HasDerivAt P (Q t) t)
    (h0 : P 0 = 0) (hI : MapsTo P (Icc 0 1) (Icc 0 1))
    (hQ : ∀ t ∈ Icc 0 1, 0 ≤ Q t)
    (hb : ∀ t ∈ Icc 0 1, |D t| ≤ d → |E t| ≤ K*(1+Q t)*(e+|D t|))
    (hs : (|D 0|+e)*Real.exp ((2*K+1)*2) ≤ d) :
    |D 1| ≤ (|D 0|+e)*Real.exp ((2*K+1)*2) := by
  let B := fun t => (|D 0|+e)*Real.exp ((2*K+1)*(t+P t))
  let U := fun t => (2*K+1)*(1+Q t)*B t
  have hB (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt B (U t) t := by
    have hh := ((((hasDerivAt_id t).add (hP t ht)).const_mul (2*K+1)).exp.const_mul
      (|D 0|+e))
    convert hh using 1 <;> simp only [id_eq, Pi.add_apply, B, U]
    ring
  have bt (t : ℝ) (ht : t ∈ Icc 0 1) : B t ≤ (|D 0|+e)*Real.exp ((2*K+1)*2) := by
    unfold B
    gcongr
    linarith [ht.2, (hI ht).2]
  have be (t : ℝ) (ht : t ∈ Icc 0 1) : e ≤ B t := by
    have hh : 0 ≤ t+P t := add_nonneg ht.1 (hI ht).1
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have start : ‖D 0‖ ≤ B 0 := by simp [B, h0, Real.norm_eq_abs, he.le]
  have H : ∀ ⦃t⦄, t ∈ Icc 0 1 → ‖D t‖ ≤ B t := by
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt) start
      (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    intro t ht hh
    have ht' := Ico_subset_Icc_self ht
    have hq : 0 < 1 + Q t := by linarith [hQ t ht']
    have hp := be t ht'
    have hpos : 0 < B t := he.trans_le hp
    rw [Real.norm_eq_abs] at hh ⊢
    have h := hb t ht' (hh.le.trans ((bt t ht').trans hs))
    rw [hh] at h
    calc
      _ ≤ K*(1+Q t)*(e+B t) := h
      _ ≤ K*(1+Q t)*(2*B t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < (2*K+1)*(1+Q t)*B t := by nlinarith [mul_pos hq hpos]
  exact (H (by simp)).trans (bt _ (by simp))

end Thirteen.Pulse
