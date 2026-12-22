module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Thirteen.Boson
open scoped BigOperators
section


def ratio (a b : ℝ) := (a+b)^2 / (b*(2*a+b))

def geometric (a : ℝ) := (a/(a+1))^2

def normal (k m : ℕ) := ∏ i : Fin m, ratio k (i.val+1)

theorem normal_succ (k m : ℕ) :
    normal k (m+1) = normal k m * ratio k (m+1) := by
  simp [normal,Fin.prod_univ_castSucc]

def shift (a b : ℝ) :=
  ((a+b+1)/(2*a+b+1)) * ((a+b+1)/(2*a+b+2)) * ((2*a+1)/(a+1)) * 2

theorem shift_zero {a : ℝ} (ha : 0 ≤ a) : shift a 0 = 1 := by
  unfold shift
  field_simp
  ring

theorem shift_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shift a b * ratio (a+1) (b+1) = ratio a (b+1) * shift a (b+1) := by
  unfold shift ratio
  field_simp
  ring

theorem shift_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : shift a b ≤ 4 := by
  have he : (a+b+1)/(2*a+b+1) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hf : (a+b+1)/(2*a+b+2) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hg : (2*a+1)/(a+1) ≤ 2 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  unfold shift
  calc
    _ ≤ (1:ℝ)*1*2*2 := by gcongr
    _ = 4 := by ring

theorem normal_shift (k m : ℕ) : normal (k+1) m = normal k m * shift k m := by
  induction m with
  | zero => simp [normal,shift_zero]
  | succ m ih =>
    simp only [normal_succ,Nat.cast_add,Nat.cast_one,ih,mul_assoc]
    rw [shift_step (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- The product of the rational bounds telescopes in the scale parameter. -/
theorem normal_le (k m : ℕ) : normal k m ≤ 4^k := by
  induction k with
  | zero =>
    have he (i : Fin m) : ratio 0 (i.val+1) = 1 := by
      unfold ratio
      field_simp
      ring
    simp [normal,he]
  | succ k ih =>
    rw [normal_shift,pow_succ]
    exact mul_le_mul ih (shift_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by unfold shift; positivity) (by positivity)


theorem geometric_pos {a : ℝ} (h : 0 < a) : 0 < geometric a := by
  unfold geometric
  positivity

theorem geometric_le_one {a : ℝ} (h : 0 < a) : geometric a ≤ 1 := by
  unfold geometric
  apply pow_le_one₀ (by positivity)
  apply (div_le_one₀ (by positivity)).mpr
  linarith

theorem geometric_bound {a : ℝ} (ha : 0 < a) (i : ℕ) :
    geometric a ^ i ≤ (a/(a+i))^2 := by
  have ha' : 0 ≤ 1/a := by positivity
  have h := one_add_mul_le_pow (a := (1:ℝ)/a) (by linarith) i
  have hi : (a+i)/a ≤ ((a+1)/a)^i := by
    rw [show (a+i)/a = 1+i*(1/a) by field_simp,
        show (a+1)/a = 1+1/a by field_simp]
    exact h
  have hg := one_div_le_one_div_of_le (by positivity : 0 < (a+i)/a) hi
  simp only [one_div, ←inv_pow, inv_div] at hg
  rw [geometric,pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) hg _

theorem geometric_ratio {a : ℝ} (ha : 0 < a) (i k : ℕ) (hi : 0 < i) :
    (∑ j : Fin k, (geometric a ^ i)^j.val) ≤ ratio a i := by
  have hu : 0 ≤ ratio a i := by unfold ratio; positivity
  have hx := geometric_pos ha
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,pow_succ,←Finset.sum_mul]
    calc
      _ ≤ 1 + ratio a i * (a/(a+i))^2 := by
        gcongr
        exact geometric_bound ha i
      _ = _ := by unfold ratio; field_simp; ring

theorem geometric_lower (r : ℕ) (hr : 0 < r) :
    (1/4:ℝ) ≤ geometric (2*r)^r := by
  have hle : (1:ℝ)/(2*r+1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith)
  have h := one_add_mul_le_pow (a := -((1:ℝ)/(2*r+1))) (by linarith) r
  have hg : (1/2:ℝ) ≤ (2*r/(2*r+1):ℝ)^r := by
    rw [show (2*r/(2*r+1):ℝ) = 1 + -(1/(2*r+1)) by field_simp; ring]
    apply le_trans _ h
    field_simp
    linarith
  rw [geometric,pow_right_comm]
  nlinarith

end
end Thirteen.Boson
