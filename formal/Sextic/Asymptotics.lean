module

public import Sextic.Orbit.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

/-! Exact growth of the proposed count. The growth of the Hilbert number
is treated separately. It lives in the extended naturals. -/

noncomputable section
open Hilbert16 Filter Topology
open scoped ENNReal

namespace Sextic

def sizeAt (n : ℕ) : ℕ := 2 * (n / 58)

def count (b : ℕ) : ℕ := (b ^ 2 - 1) * b ^ 4

def countAt (n : ℕ) : ℕ := count (sizeAt n)

theorem size_bounds (n : ℕ) :
    29 * sizeAt n ≤ n ∧ n < 29 * sizeAt n + 58 := by
  unfold sizeAt
  omega

theorem size_valid (n : ℕ) (h : 58 ≤ n) : 2 ≤ sizeAt n ∧ Even (sizeAt n) := by
  unfold sizeAt
  constructor
  · omega
  · exact ⟨n / 58, by omega⟩

theorem size_ratio :
    Tendsto (fun n : ℕ => (sizeAt n : ℝ) / n) atTop (𝓝 (1 / 29 : ℝ)) := by
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ => (1 / 29 : ℝ) - 2 * (1 / (n : ℝ)))
      atTop (𝓝 (1 / 29 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 / 29 : ℝ))).sub (hone.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu : (n : ℝ) < 29 * (sizeAt n : ℝ) + 58 := by
      exact_mod_cast (size_bounds n).2
    rw [le_div_iff₀ hp]
    rw [sub_mul, mul_assoc, one_div_mul_cancel hp.ne', mul_one]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 29 * (sizeAt n : ℝ) ≤ n := by exact_mod_cast (size_bounds n).1
    rw [div_le_iff₀ hp]
    linarith

theorem count_ratio :
    Tendsto (fun n : ℕ => (countAt n : ℝ) / (n : ℝ)^6)
      atTop (𝓝 (1 / (29 : ℝ)^6)) := by
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (size_ratio.pow 6).sub ((size_ratio.pow 4).mul (hone.pow 2))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, one_div_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 58] with n hn
  have hb := (size_valid n hn).1
  have hs : 1 ≤ sizeAt n ^ 2 := by nlinarith
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [countAt, count, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_pow, Nat.cast_one]
  field_simp

/-- The isolated geometric orbits in any one field give a lower bound on the supremum. -/
theorem field_le_hilbert {V : Field} {n : ℕ} (h : DegreeLE V n) :
    (limitCycles V).encard ≤ hilbertNumber n :=
  le_iSup_of_le V (le_iSup_of_le h le_rfl)

def hilbertRatio (n : ℕ) : ℝ≥0∞ := (hilbertNumber n : ℝ≥0∞) / (n : ℝ≥0∞)^6

/-- This inequality needs a separate input of genuine cycle bounds. -/
theorem liminf_of_count_le
    (h : ∀ᶠ n in atTop, (countAt n : ℕ∞) ≤ hilbertNumber n) :
    ENNReal.ofReal (1 / (29 : ℝ)^6) ≤ liminf hilbertRatio atTop := by
  have hlim := (ENNReal.tendsto_ofReal count_ratio).liminf_eq
  rw [← hlim]
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : (countAt n : ℝ≥0∞) ≤ (hilbertNumber n : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono hn
  simp only [hilbertRatio, ENNReal.ofReal_div_of_pos (pow_pos hnpos 6),
    ENNReal.ofReal_pow hnpos.le, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right hs _

theorem count_exceeds_quartic :
    ∀ᶠ n : ℕ in atTop, n^4 < countAt n := by
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hzero : Tendsto (fun n : ℕ => (1 / (n : ℝ))^2) atTop (𝓝 0) := by
    simpa using hone.pow 2
  have hh := hzero.eventually_lt count_ratio (by positivity)
  filter_upwards [hh, eventually_ge_atTop 1] with n hn hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmul := (lt_div_iff₀ (pow_pos hnpos 6)).mp hn
  have he : (1 / (n : ℝ))^2 * (n : ℝ)^6 = (n : ℝ)^4 := by
    field_simp
  rw [he] at hmul
  exact_mod_cast hmul

end Sextic
