module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mass of an oriented impulse

The signed density `w / (v^2 + w^2)` is absolutely integrable.
Travel from negative to positive infinity when `w > 0`, and the reverse
when `w < 0`, gives the same mass π. Both the full Lebesgue integral
and the limit of oriented interval integrals are treated here.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Sextic.Passage

def weight (v : ℝ) := 1 / (1 + v ^ 2)

theorem weight_pos (v : ℝ) : 0 < weight v := by unfold weight; positivity

theorem weight_le_one (v : ℝ) : weight v ≤ 1 := by
  unfold weight
  rw [div_le_one (by positivity)]
  linarith [sq_nonneg v]

theorem continuous_weight : Continuous weight := by
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)

theorem weight_interval_limit :
    Tendsto (fun b : ℝ => ∫ v in -b..b, weight v) atTop (𝓝 Real.pi) := by
  have h := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  simpa only [weight, integral_one_div_one_add_sq, Real.arctan_neg, sub_neg_eq_add,
    add_halves] using h.add h

theorem weight_integrable : Integrable weight := by
  apply integrable_of_intervalIntegral_norm_tendsto (a := fun b : ℝ => -b)
    (b := fun b : ℝ => b) Real.pi (fun b => continuous_weight.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id
  simpa only [Real.norm_eq_abs, abs_of_pos (weight_pos _)] using weight_interval_limit

theorem integral_weight : (∫ v, weight v) = Real.pi :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral weight_integrable
    tendsto_neg_atTop_atBot tendsto_id) weight_interval_limit

def impulse (w v : ℝ) := w / (v ^ 2 + w ^ 2)

theorem impulse_eq {w : ℝ} (hw : w ≠ 0) (v : ℝ) :
    impulse w v = w⁻¹ * weight (v / w) := by
  unfold impulse weight
  field_simp
  ring

theorem impulse_integrable {w : ℝ} (hw : w ≠ 0) : Integrable (impulse w) := by
  rw [show impulse w = fun v => w⁻¹ * weight (v / w) from funext (impulse_eq hw)]
  exact (weight_integrable.comp_div hw).const_mul _

/-- Unit direction of travel on a patch where the transverse speed is nonzero. -/
def direction (w : ℝ) : ℝ := if 0 < w then 1 else -1

@[simp] theorem direction_sq (w : ℝ) : direction w ^ 2 = 1 := by
  unfold direction
  split <;> norm_num

theorem integral_impulse {w : ℝ} (hw : w ≠ 0) :
    (∫ v, impulse w v) = direction w * Real.pi := by
  simp_rw [impulse_eq hw]
  rw [integral_const_mul, Measure.integral_comp_div, integral_weight, smul_eq_mul]
  unfold direction
  split
  · rename_i h
    rw [abs_of_pos h]
    field_simp
  · rename_i h
    rw [abs_of_nonpos (not_lt.mp h)]
    field_simp

theorem oriented_integral_impulse {w : ℝ} (hw : w ≠ 0) :
    direction w * (∫ v, impulse w v) = Real.pi := by
  rw [integral_impulse hw, ← mul_assoc, ← pow_two, direction_sq, one_mul]

theorem oriented_impulse_limit {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun b : ℝ => ∫ v in -(direction w * b)..(direction w * b), impulse w v)
      atTop (𝓝 Real.pi) := by
  have h := intervalIntegral_tendsto_integral (impulse_integrable hw)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have he (b : ℝ) : (∫ v in -(direction w * b)..(direction w * b), impulse w v) =
      direction w * ∫ v in -b..b, impulse w v := by
    unfold direction
    split
    · simp
    · simp only [neg_one_mul, neg_neg]
      exact intervalIntegral.integral_symm _ _
  simpa only [he, oriented_integral_impulse hw, id_eq] using h.const_mul (direction w)

end Sextic.Passage
