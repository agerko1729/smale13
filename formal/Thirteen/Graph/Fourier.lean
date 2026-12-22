module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Thirteen.Graph
open scoped BigOperators

variable {A : Type*} [CommRing A]

/-- Geometric sums factor when doubling their length. -/
theorem sum_double (m : ℕ) (w : A) :
    ∑ j ∈ Finset.range (m + m), w ^ j =
    (1 + w ^ m) * ∑ j ∈ Finset.range m, w ^ j := by
  rw [Finset.sum_range_add]
  simp_rw [pow_add]
  rw [← Finset.mul_sum]
  ring

/-- Nonzero Fourier frequencies sum to zero even over a commutative ring,
    provided the half-period power of the root is minus one. -/
theorem principal_sum (k : ℕ) (w : A) (hw : w ^ (2^k) = -1)
    (d : ℕ) (hd : 0 < d) (hd' : d < 2^(k+1)) :
    ∑ j ∈ Finset.range (2^(k+1)), (w^d)^j = 0 := by
  induction k generalizing w d with
  | zero =>
    have : d = 1 := by norm_num at hd'; omega
    simp only [pow_zero, pow_one] at hw
    subst d
    subst w
    simp [Finset.sum_range_succ]
  | succ k ih =>
    have hs : 2 ^ (k + 1 + 1) = 2 ^ (k+1) + 2 ^ (k+1) := by rw [pow_succ]; omega
    rw [hs, sum_double]
    rcases Nat.even_or_odd d with ⟨e, he⟩ | he
    · have he' : 0 < e ∧ e < 2^(k+1) := by rw [hs] at hd'; omega
      have hw' : (w^2) ^ (2^k) = -1 := by rw [← pow_mul, mul_comm, ← pow_succ, hw]
      have hdw : w^d = (w^2)^e := by rw [← pow_mul, he, two_mul]
      rw [hdw, ih _ hw' _ he'.1 he'.2, mul_zero]
    · have hdw : (w^d)^(2^(k+1)) = -1 := by
        rw [← pow_mul, mul_comm, pow_mul, hw, he.neg_one_pow]
      rw [hdw, add_neg_cancel, zero_mul]

/-- The transform uses nonnegative powers of the chosen root. -/
def fourier {M : ℕ} (w : A) (x : Fin M → A) (j : Fin M) : A :=
  ∑ i, (w ^ i.val) ^ j.val * x i

/-- Orthogonality of finite characters without division by root differences. -/
theorem orthogonality {M k : ℕ} (hm : M = 2^(k+1)) (w : A) (hw : w ^ (2^k) = -1)
    (i j : Fin M) :
    ∑ z : Fin M, (w ^ (M - i.val)) ^ z.val * (w ^ j.val) ^ z.val =
      if i = j then (M : A) else 0 := by
  have hM : w^M = 1 := by rw [hm, pow_succ, pow_mul, hw]; ring
  simp_rw [← mul_pow, ← pow_add]
  by_cases h : i = j
  · subst j
    simp [Nat.sub_add_cancel (Nat.le_of_lt i.isLt), hM]
  rw [ite_eq_right h]
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  obtain ⟨d, hd, hd', he⟩ : ∃ d, 0 < d ∧ d < M ∧ w ^ (M - i.val + j.val) = w ^ d := by
    by_cases hij : i.val < j.val
    · refine ⟨j.val-i.val, by omega, by omega, ?_⟩
      have hsum : M - i.val + j.val = M + (j.val-i.val) := by omega
      rw [hsum, pow_add, hM, one_mul]
    · exact ⟨M-i.val+j.val, by omega, by omega, rfl⟩
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range, hm]
  exact principal_sum k w hw d hd (hm ▸ hd')

theorem fourier_injective {M k : ℕ} (hm : M = 2^(k+1)) (w : A)
    (hw : w ^ (2^k) = -1) (hu : IsUnit (M : A)) :
    Function.Injective (fourier (M := M) w) := by
  have aux (x : Fin M → A) (i : Fin M) :
      ∑ z : Fin M, (w ^ (M-i.val)) ^ z.val * fourier w x z = (M : A) * x i := by
    simp only [fourier, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonality hm w hw]
    simp
  intro x y hxy
  funext i
  apply hu.mul_left_cancel
  rw [← aux, ← aux, hxy]


/-- Least significant radix digit first. -/
def merge {r : ℕ} (a b : Fin r) : Fin (r*r) := finProdFinEquiv (b,a)

@[simp] theorem merge_val {r : ℕ} (a b : Fin r) :
    (merge a b).val = a.val + r*b.val := rfl

theorem sum_merge {r : ℕ} {T : Type*} [AddCommMonoid T] (f : Fin (r*r) → T) :
    ∑ j, f j = ∑ a, ∑ b, f (merge a b) := by
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem merge_surj {r : ℕ} (i : Fin (r*r)) : ∃ a b, merge a b = i := by
  obtain ⟨⟨b,a⟩, h⟩ := finProdFinEquiv.surjective i
  exact ⟨a,b,h⟩

/-- The first stage of a radix-r transform uses only one input row. -/
def pass {r : ℕ} (w : A) (x : Fin (r*r) → A) (a u : Fin r) : A :=
  ∑ b : Fin r, w ^ (r*b.val*u.val) * x (merge a b)

theorem radix {r : ℕ} (w : A) (hw : w^(r*r) = 1)
    (x : Fin (r*r) → A) (u v : Fin r) :
    fourier w x (merge u v) =
      ∑ a : Fin r, w ^ (a.val * (merge u v).val) * pass w x a u := by
  rw [fourier, sum_merge]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hi : (merge a b).val * (merge u v).val =
      a.val * (merge u v).val + r*b.val*u.val + (r*r)*(b.val*v.val) := by
    simp only [merge_val]
    ring
  rw [← pow_mul, hi, pow_add, pow_add, pow_mul w (r*r), hw, one_pow, mul_one, mul_assoc]

end Thirteen.Graph
