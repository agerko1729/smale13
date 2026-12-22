module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Thirteen.Graph
open scoped BigOperators

variable {A : Type*} [CommSemiring A]

/-- Input digits have support in the lower half of the array. -/
def padded {M : ℕ} (x : Fin M → A) : Prop :=
  ∀ i, M ≤ i.val * 2 → x i = 0

/-- Coefficients of the ordinary square with no carry. -/
def square {M : ℕ} (x : Fin M → A) (k : Fin M) : A :=
  ∑ i, ∑ j, if i.val + j.val = k.val then x i * x j else 0

def eval {M : ℕ} (z : A) (x : Fin M → A) : A :=
  ∑ i, z ^ i.val * x i

theorem eval_square {M : ℕ} (z : A) (x : Fin M → A) (hx : padded x) :
    eval z (square x) = (eval z x)^2 := by
  unfold eval square
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + j.val < M
  · let k : Fin M := ⟨_,h⟩
    have he (b : Fin M) : i.val + j.val = b.val ↔ k = b := by
      change k.val = b.val ↔ k = b
      exact Fin.ext_iff.symm
    simp only [mul_ite, mul_zero, he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [k, pow_add]
    ring
  · have hz : x i = 0 ∨ x j = 0 := by
      by_cases h' : M ≤ i.val * 2
      · exact Or.inl (hx i h')
      · exact Or.inr (hx j (by omega))
    rcases hz with hi | hj
    · simp [hi]
    · simp [hj]

@[simp] theorem square_cast {M : ℕ} (x : Fin M → ℕ) (k : Fin M) :
    ((square x k : ℕ) : A) = square (fun i => (x i : A)) k := by
  simp [square, Nat.cast_sum, Nat.cast_ite]

theorem padded_cast {M : ℕ} {x : Fin M → ℕ} (hx : padded x) :
    padded (fun i => (x i : A)) := by
  intro i hi
  simp [hx i hi]

theorem sq_le_pow (m : ℕ) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem square_lt {M : ℕ} (hm : 4 ≤ M) (x : Fin M → ℕ)
    (hx : ∀ i, x i < 2^M) (k : Fin M) :
    square x k < 2^(3*M) + 1 := by
  calc
    square x k ≤ ∑ _ : Fin M, ∑ _ : Fin M, (2^M * 2^M : ℕ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · exact Nat.mul_le_mul (hx i).le (hx j).le
      · exact Nat.zero_le _
    _ = (M*M) * (2^M * 2^M) := by simp [mul_assoc]
    _ ≤ 2^M * (2^M * 2^M) := Nat.mul_le_mul_right _ (sq_le_pow M hm)
    _ < 2^(3*M) + 1 := by rw [← pow_add, ← pow_add, show M + (M + M) = 3*M by omega]; omega

end Thirteen.Graph
