module

public import Sextic.DegreeShear
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Equation (6) and the positive time factor

The space coordinates are x 0 = t and x 1 = z. The derivative of g is
supplied as the univariate rational function U/E².
-/

noncomputable section

namespace Sextic.Degree

open Hilbert16 MvPolynomial

def Data.regular (a : Data) : Prop :=
  0 < a.d ∧ 1 < a.K ∧ 0 < a.R ∧ ∀ t : ℝ, a.E.eval t ≠ 0

def gPrime (a : Data) (t : ℝ) : ℝ := a.U.eval t / a.E.eval t ^ 2

def Z (a : Data) (t z : ℝ) : ℝ :=
  (-z^2 * gPrime a t + a.d^2 * a.W.eval t) / (z^2 + a.d^2)

def L (a : Data) (t z : ℝ) : ℝ :=
  (2*z*a.ρ^2*t*(1-t^2)) / ((z^2+a.ρ^2) * (a.c*z^2 + (a.c-2)*a.ρ^2*t^2 + a.ρ^3))

def J (a : Data) (t z : ℝ) : ℝ :=
  (a.μ * a.W.eval t ^ 2 * t^2) / (z^2 + a.μ^2 * a.W.eval t ^ 2 + a.μ^4)

def B (a : Data) (t z : ℝ) : ℝ := a.d * a.S.eval t / (2*a.K*((z+2*a.R)^2+a.d^2))

def rational (a : Data) (x : Plane) : Plane :=
  let t := x 0
  let z := x 1
  ![1 + z/(2*a.R) + Z a t z * L a t z + a.ε * J a t z - a.ε * B a t z, Z a t z]

theorem two_lt_c {a : Data} (h : a.regular) : 2 < a.c := by
  unfold Data.c
  rw [lt_div_iff₀ (sub_pos.mpr h.2.1)]
  linarith

theorem denominators_pos {a : Data} (h : a.regular) (x : Plane) :
    0 < eval x (zDen a) ∧ 0 < eval x (lDen a) ∧
    0 < eval x (jDen a) ∧ 0 < eval x (bDen a) := by
  have hd := h.1
  have he := h.2.2.2 (x 0)
  have hr : 0 < a.ρ := pow_pos hd _
  have hm : 0 < a.μ := pow_pos hd _
  have hc : 0 < a.c := by linarith [two_lt_c h]
  have hc' : 0 < a.c - 2 := sub_pos.mpr (two_lt_c h)
  simp only [zDen, lDen, jDen, bDen, map_mul, map_pow, map_add, eval_horizontal, eval_X, eval_C]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

theorem denominator_pos {a : Data} (h : a.regular) (x : Plane) :
    0 < eval x (denominator a) := by
  obtain ⟨hz, hl, hj, hb⟩ := denominators_pos h x
  simp only [denominator, map_mul]
  positivity

theorem eval_D (a : Data) (x : Plane) : eval x (D a) = 1 + x 1 / (2*a.R) := by
  simp [D, div_eq_mul_inv]

theorem eval_zNum {a : Data} (h : a.regular) (x : Plane) :
    eval x (zNum a) = Z a (x 0) (x 1) * eval x (zDen a) := by
  have hd := h.1
  have he := h.2.2.2 (x 0)
  have hpos : 0 < x 1 ^ 2 + a.d ^ 2 := by positivity
  simp only [zNum, zDen, Z, gPrime, map_mul, map_sub, map_pow, map_add,
    eval_horizontal, eval_X, eval_C]
  field_simp [he, hpos.ne']
  ring

theorem eval_lNum {a : Data} (h : a.regular) (x : Plane) :
    eval x (lNum a) = L a (x 0) (x 1) * eval x (lDen a) := by
  have hl := (denominators_pos h x).2.1
  simp only [lNum, lDen, L, map_mul, map_sub, map_pow, map_add, eval_X, eval_C] at hl ⊢
  rw [div_mul_cancel₀ _ hl.ne']
  ring

theorem eval_jNum {a : Data} (h : a.regular) (x : Plane) :
    eval x (jNum a) = J a (x 0) (x 1) * eval x (jDen a) := by
  have hj := (denominators_pos h x).2.2.1
  simp only [jNum, jDen, J, map_mul, map_pow, map_add, eval_horizontal, eval_X, eval_C] at hj ⊢
  rw [div_mul_cancel₀ _ hj.ne']

theorem eval_bNum {a : Data} (h : a.regular) (x : Plane) :
    eval x (bNum a) = B a (x 0) (x 1) * eval x (bDen a) := by
  have hb := (denominators_pos h x).2.2.2
  simp only [bNum, bDen, B, map_mul, map_pow, map_add, eval_horizontal, eval_X, eval_C] at hb ⊢
  rw [← div_div _ (2*a.K), div_mul_cancel₀ _ hb.ne', div_mul_eq_mul_div]

/-- Multiplying (6) by its positive factor gives exactly the cleared pair. -/
theorem cleared_velocity {a : Data} (h : a.regular) (x : Plane) :
    velocity (clearedField a) x = eval x (denominator a) • rational a x := by
  ext i
  fin_cases i <;> simp [velocity, clearedField, cleared, rational, denominator, eval_D,
    eval_zNum h, eval_lNum h, eval_jNum h, eval_bNum h] <;> ring

theorem J_nonneg (a : Data) (t z : ℝ) : 0 ≤ J a t z := by
  unfold J Data.μ
  positivity

theorem bottom_section {a : Data} (hS : a.S.eval 0 = 0) (z : ℝ) :
    rational a ![0, z] 0 = 1 + z/(2*a.R) := by
  simp [rational, L, J, B, hS]

theorem bottom_section_neg {a : Data} (h : a.regular) (hS : a.S.eval 0 = 0)
    {z : ℝ} (hz : z < -2*a.R) : velocity (clearedField a) ![0, z] 0 < 0 := by
  rw [cleared_velocity h, Pi.smul_apply, smul_eq_mul, bottom_section hS]
  apply mul_neg_of_pos_of_neg (denominator_pos h _)
  have : z / (2*a.R) < -1 := (div_lt_iff₀ (by linarith [h.2.2.1])).mpr (by linarith)
  linarith

end Sextic.Degree
