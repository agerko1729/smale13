module

public import Thirteen.Graph.Bits

@[expose] public section

noncomputable section
namespace Thirteen.Graph
open scoped BigOperators

/-- Temperature chosen large enough even if witnesses have many encodings. -/
def temperature (r : ℕ) : ℝ := Fintype.card (Wire r → Bool)

def coeff {r : ℕ} (v : Wire r) : ℝ :=
  (-1 : ℝ) ^ place false v * Real.exp (- temperature r * place true v)

def rate {r : ℕ} (v : Wire r) : ℝ :=
  2 * temperature r * place false v

theorem bit_product {r : ℕ} (x : Wire r → Bool) (s : ℝ) :
    (∏ v, if x v then coeff v * Real.exp (rate v * s) else 1) =
      (-1 : ℝ) ^ total (place false) x *
        Real.exp (temperature r * (2 * s * total (place false) x - total (place true) x)) := by
  let i (v : Wire r) : ℕ := if x v then place false v else 0
  let o (v : Wire r) : ℕ := if x v then place true v else 0
  have term (v : Wire r) :
      (if x v then coeff v * Real.exp (rate v * s) else 1) =
        (-1 : ℝ)^i v * Real.exp (temperature r * (2*s*i v-o v)) := by
    by_cases h : x v = true
    · simp only [h, ↓reduceIte, coeff, rate, i, o, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · simp [i, o, h]
  simp_rw [term]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  rfl

def rescaled {r : ℕ} (t : ℕ) (x : Wire r → Bool) : ℝ :=
  (-1 : ℝ)^t * Real.exp (temperature r * (1-(t : ℝ)^2)) *
    ((∏ a, table a x) * ∏ v, if x v then coeff v * Real.exp (rate v * t) else 1)

theorem rescaled_good {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (x : Wire r → Bool) (hx : Good (decode x)) :
    rescaled t x =
      (-1 : ℝ)^(t + total (place false) x) *
        Real.exp (temperature r * (1-((t : ℝ)-total (place false) x)^2)) := by
  rw [rescaled, table_good x hx, one_mul, bit_product, total_square hm hm' hx,
    Nat.cast_pow, mul_mul_mul_comm, ← pow_add, ← Real.exp_add]
  congr 2
  ring

theorem sign_cases (t : ℕ) : (-1 : ℝ)^t = 1 ∨ (-1 : ℝ)^t = -1 := by
  rcases Nat.even_or_odd t with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem rescaled_hit {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (x : Wire r → Bool) (hx : Good (decode x))
    (he : total (place false) x = t) :
    rescaled t x = Real.exp (temperature r) := by
  rw [rescaled_good hm hm' t x hx, he]
  have ht : Even (t+t) := ⟨t,rfl⟩
  simp [ht.neg_one_pow]

theorem rescaled_lower {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (x : Wire r → Bool) : -1 ≤ rescaled t x := by
  by_cases hx : Good (decode x)
  · by_cases he : total (place false) x = t
    · rw [rescaled_hit hm hm' t x hx he]
      linarith [Real.exp_pos (temperature r)]
    have hdiff : 1 ≤ ((t : ℝ) - total (place false) x)^2 := by
      rcases lt_or_gt_of_ne he with h | h
      · have hd : (total (place false) x : ℝ) + 1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith
      · have hd : (t : ℝ) + 1 ≤ total (place false) x := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith
    have ht : 0 ≤ temperature r := Nat.cast_nonneg _
    let y := temperature r * (1-((t : ℝ)-total (place false) x)^2)
    have hy : y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
    have hy' : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
    rw [rescaled_good hm hm' t x hx]
    change -1 ≤ (-1 : ℝ)^_ * Real.exp y
    rcases sign_cases (t + total (place false) x) with h | h <;>
      rw [h] <;> linarith [Real.exp_pos y]
  · rw [rescaled, table_bad x hx]; simp

theorem gaussian_sign {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (ht : t < 2^((r*r)*((r*r)/2))) :
    0 < (-1 : ℝ)^t * weighted (Wire r) (Fin r) table coeff rate (t : ℝ) := by
  classical
  obtain ⟨x, hx, he⟩ := bits_accepted hm hm' t ht
  have term (y : Wire r → Bool) :
      -1 + (if y = x then temperature r + 1 else 0) ≤ rescaled t y := by
    by_cases h : y = x
    · subst y; simp only [↓reduceIte, rescaled_hit hm hm' t x hx he]
      linarith [Real.add_one_le_exp (temperature r)]
    · simp only [h, ↓reduceIte, add_zero]
      exact rescaled_lower hm hm' t y
  have hp : 0 < ∑ y : Wire r → Bool, rescaled t y := by
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun y _ => term y)
    have lhs : (∑ y : Wire r → Bool, (-1 + (if y = x then temperature r + 1 else 0))) = 1 := by
      rw [Finset.sum_add_distrib]
      simp [temperature]
    rw [lhs] at bound
    exact lt_of_lt_of_le zero_lt_one bound
  unfold rescaled at hp
  rw [← Finset.mul_sum, mul_right_comm] at hp
  exact pos_of_mul_pos_left hp (Real.exp_nonneg _)

end Thirteen.Graph
