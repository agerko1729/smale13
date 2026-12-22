module

public import Thirteen.Factory.Background
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells

/-- Smooth signed powers of the horizontal coordinate in t = x²/2. -/
def xp (k : ℕ) (t : ℝ) := (2*t)^((k:ℝ)/2)

theorem xp_smooth {k : ℕ} (h : 4 ≤ k) : ContDiff ℝ 2 (xp k) := by
  have h' : (4:ℝ) ≤ k := by exact_mod_cast h
  have hr := Real.contDiff_rpow_const_of_le (n := 2) (p := (k:ℝ)/2) (by push_cast; linarith)
  exact hr.comp (contDiff_const.mul contDiff_id)

theorem xp_eq (k : ℕ) {t : ℝ} (h : 0 ≤ t) : xp k t = (Real.sqrt (2*t))^k := by
  rw [xp,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem xp_pos (k : ℕ) {t : ℝ} (h : 0 < t) : 0 < xp k t := by unfold xp; positivity

theorem xp_d : HasDerivAt (xp 5) (5/2*xp 5 1) 1 := by
  have h := ((hasDerivAt_id' (1:ℝ)).const_mul 2).rpow_const (p := (5:ℝ)/2) (by left; norm_num)
  refine h.congr_deriv ?_
  unfold xp
  rw [Real.rpow_sub_one (by norm_num)]
  norm_num
  ring

def tilt (m n : ℕ) (t : ℝ) := xp 5 t * (7-5*t) * (background m n t)^2

def lever (m n : ℕ) (t : ℝ) := tilt m n t * (t-1)^2

def bare (m n : ℕ) (σ : ℝ) (y : Knobs) (t : ℝ) :=
  background m n t + σ*(y.1*tilt m n t + y.2*lever m n t)

variable (m n : ℕ)

theorem tilt_smooth : ContDiff ℝ 2 (tilt m n) :=
  ((xp_smooth (by decide)).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    ((smooth m n).pow 2)

theorem lever_smooth : ContDiff ℝ 2 (lever m n) :=
  (tilt_smooth m n).mul ((contDiff_id.sub contDiff_const).pow 2)

theorem tilt_nonneg {t : ℝ} (h : t ∈ Icc 0 (7/5)) : 0 ≤ tilt m n t := by
  unfold tilt xp
  have h₀ := h.1
  have h₁ : 0 ≤ 7-5*t := by linarith [h.2]
  positivity

theorem tilt_pos {t : ℝ} (h : t ∈ Ico (1/8) (7/5)) (hne : t ≠ summit m n) :
    0 < tilt m n t := by
  have hn : background m n t ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hne) (root_pos m n h.1).ne') (root_summit m n).ne'
  exact mul_pos (mul_pos (xp_pos _ (by linarith [h.1])) (by linarith [h.2])) (sq_pos_of_ne_zero hn)

@[simp] theorem tilt_summit : tilt m n (summit m n) = 0 := by simp [tilt,summit_zero]

@[simp] theorem lever_summit : lever m n (summit m n) = 0 := by simp [lever]

@[simp] theorem lever_one : lever m n 1 = 0 := by simp [lever]

theorem tilt_one_d : HasDerivAt (tilt m n) 0 1 := by
  have h := bg_deriv m n (t := 1) (by norm_num)
  rw [rate_zero] at h
  refine ((xp_d.fun_mul (((hasDerivAt_id' (1:ℝ)).const_mul 5).const_sub 7)).fun_mul
    (h.pow 2)).congr_deriv ?_
  ring

theorem tilt_summit_d : HasDerivAt (tilt m n) 0 (summit m n) := by
  have h := bg_deriv m n (t := summit m n) (by linarith [(summit_bounds m n).1])
  have hd := ((xp_smooth (k := 5) (by decide)).differentiable (by norm_num) (summit m n)).hasDerivAt
  refine ((hd.fun_mul (((hasDerivAt_id' _).const_mul 5).const_sub 7)).fun_mul
    (h.pow 2)).congr_deriv ?_
  simp [summit_zero]

theorem lever_one_d : HasDerivAt (lever m n) 0 1 := by
  refine ((tilt_one_d m n).fun_mul (((hasDerivAt_id' (1:ℝ)).sub_const 1).pow 2)).congr_deriv ?_
  norm_num

theorem lever_summit_d : HasDerivAt (lever m n) 0 (summit m n) := by
  refine ((tilt_summit_d m n).fun_mul (((hasDerivAt_id' _).sub_const 1).pow 2)).congr_deriv ?_
  simp

end Wells

end Thirteen.Classic.Tuning
