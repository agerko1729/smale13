module

public import Thirteen.Forcing
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter intervalIntegral
open scoped Topology

def raw (ω r t : ℝ) := (r^2 + Real.sin (ω*(t-1/2))^2)⁻¹
def mass (ω r : ℝ) := ∫ t in (0 : ℝ)..1, raw ω r t
def rate (ω r t : ℝ) := raw ω r t / mass ω r
def clock (ω r t : ℝ) := (∫ x in (0 : ℝ)..t, raw ω r x) / mass ω r

variable {ω r : ℝ}

theorem raw_pos (hr : 0 < r) (t : ℝ) : 0 < raw ω r t := by
  unfold raw
  positivity

theorem raw_cont (hr : 0 < r) : Continuous (raw ω r) := by
  unfold raw
  apply Continuous.inv₀
  · fun_prop
  · intro t; positivity

theorem mass_pos (hr : 0 < r) : 0 < mass ω r :=
  integral_pos zero_lt_one (raw_cont hr).continuousOn (fun t _ => (raw_pos hr t).le)
    ⟨0, by simp, raw_pos hr _⟩

theorem mass_inv_le (hr : 0 < r) (hr' : r ≤ 1/2) :
    (mass ω r)⁻¹ ≤ r * (1+ω^2) := by
  let c := (r^2 * (1+ω^2))⁻¹
  have lo (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) (1/2+r)) : c ≤ raw ω r x := by
    have hh : (x-1/2)^2 ≤ r^2 := by
      gcongr <;> linarith [hx.1, hx.2]
    have ee : Real.sin (ω*(x-1/2))^2 ≤ ω^2 * r^2 := by
      refine Real.sin_sq_le_sq.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    unfold c raw
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    linarith
  have hl : (r * (1+ω^2))⁻¹ ≤ mass ω r := by
    have h := raw_cont (ω := ω) hr
    calc
      _ = ∫ _ in (1/2 : ℝ)..(1/2+r), c := by
        rw [integral_const, smul_eq_mul]
        unfold c
        field_simp
        ring
      _ ≤ ∫ t in (1/2 : ℝ)..(1/2+r), raw ω r t :=
        integral_mono_on (by linarith) intervalIntegrable_const (h.intervalIntegrable _ _) lo
      _ ≤ _ := integral_mono_interval (by norm_num) (by linarith) (by linarith)
        (.of_forall (fun t => (raw_pos hr t).le)) (h.intervalIntegrable _ _)
  exact (inv_le_comm₀ (mass_pos hr) (by positivity)).mpr hl

theorem rate_pos (hr : 0 < r) (t : ℝ) : 0 < rate ω r t :=
  div_pos (raw_pos hr _) (mass_pos hr)

theorem clock_deriv (hr : 0 < r) (t : ℝ) : HasDerivAt (clock ω r) (rate ω r t) t := by
  have h := raw_cont (ω := ω) hr
  exact (integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).div_const _

@[simp] theorem clock_zero : clock ω r 0 = 0 := by simp [clock]

theorem clock_one (hr : 0 < r) : clock ω r 1 = 1 := div_self (mass_pos hr).ne'

theorem clock_slot (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 1) : clock ω r t ∈ Icc 0 1 := by
  have hm : Monotone (clock ω r) := monotone_of_deriv_nonneg
    (fun x => (clock_deriv hr x).differentiableAt)
    (fun x => by rw [(clock_deriv hr x).deriv]; exact (rate_pos hr x).le)
  constructor
  · simpa using hm ht.1
  · simpa [clock_one hr] using hm ht.2

end Thirteen.Pulse
