module

public import Thirteen.Graph.Gaussian

@[expose] public section

noncomputable section
namespace Thirteen.Graph
open scoped BigOperators

theorem alternates_of_sign {f : ℝ → ℝ} {n : ℕ}
    (h : ∀ t : ℕ, t < 2^n → 0 < (-1 : ℝ)^t * f t) :
    Alternates (R := 2^n - 1) (fun i => f i.val) := by
  intro i
  have a := h i.val (by have := i.isLt; omega)
  have b := h (i.val + 1) (by have := i.isLt; omega)
  rw [pow_succ] at b
  change f (i.val : ℝ) * f (↑(i.val + 1) : ℝ) < 0
  rcases sign_cases i.val with he | he
  · rw [he, one_mul] at a
    rw [he, one_mul, neg_one_mul] at b
    exact mul_neg_of_pos_of_neg a (neg_pos.mp b)
  · rw [he, neg_one_mul] at a
    rw [he, neg_mul_neg, one_mul, one_mul] at b
    exact mul_neg_of_neg_of_pos (neg_pos.mp a) b

theorem budget_range {r : ℕ} (hr : 2 ≤ r) :
    let n := (r*r)*((r*r)/2)
    r ≤ n ∧ n ≤ budget r ∧ budget r ≤ 100 * n := by
  have hm : 4 ≤ r*r := Nat.mul_le_mul hr hr
  have h1 : r ≤ r*r := by nlinarith
  have h2 : 1 ≤ (r*r)/2 := by omega
  have h3 : (r*r)/2 ≤ 12*(3*(r*r)+1) := by omega
  have h4 : 12*(3*(r*r)+1) ≤ 100*((r*r)/2) := by omega
  simp only [budget]
  constructor
  · exact h1.trans (by simpa using Nat.mul_le_mul_left (r*r) h2)
  constructor
  · calc
      _ ≤ (r*r) * (12*(3*(r*r)+1)) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  · calc
      _ = (r*r) * (12*(3*(r*r)+1)) := by ring
      _ ≤ (r*r) * (100*((r*r)/2)) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring

/-- Sparse Boolean sums have arbitrarily long runs of alternating signs.
    Their incidence budget grows only linearly in the log of the run length. -/
theorem graph_bound (J n₀ : ℕ) :
    ∃ r n N : ℕ, n₀ ≤ n ∧ n ≤ N ∧ N ≤ 100*n ∧
      SparseIncidence N 1 J (Wire r) (Fin r) scope table ∧
      Alternates (R := 2^n - 1) (fun i =>
        weighted (Wire r) (Fin r) table coeff rate (i.val : ℝ)) := by
  let d := J + n₀ + 1
  let r := 2^(d+1)
  have hd : d+1 < r := Nat.lt_two_pow_self
  have hr : 2 ≤ r := by omega
  have hJ : J ≤ r := by unfold d at hd; omega
  have hn : n₀ ≤ r := by unfold d at hd; omega
  have hm : r*r = 2^((2*d+1)+1) := by
    unfold r
    rw [← pow_add]
    congr 1
    omega
  have hm' : 4 ≤ r*r := Nat.mul_le_mul hr hr
  let n := (r*r)*((r*r)/2)
  obtain ⟨h1,h2,h3⟩ := budget_range hr
  exact ⟨r,n,budget r, hn.trans h1, h2, h3, sparse hJ,
    alternates_of_sign (gaussian_sign hm hm')⟩

end Thirteen.Graph
