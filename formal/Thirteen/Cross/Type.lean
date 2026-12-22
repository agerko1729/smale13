module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

abbrev P := Nat.Partition

/-- The side-channel index is a bounded grade and a partition. -/
structure Factor (m n L : ℕ) (f : P m → P n → P m → P n → ℝ) where
  left : Fin ((L+1)^2) → P L → P m → P n → ℝ
  right : Fin ((L+1)^2) → P L → P m → P n → ℝ
  eqn : ∀ a b c d, ∑ i, ∑ p, left i p a b * right i p c d = f a b c d

/-- A decomposition of two equality constraints with two possible regroupings. -/
structure Crossing (m n : ℕ) where
  card : ℕ
  small : card ≤ (2*(m+n+1))^4
  piece : Fin card → P m → P n → P m → P n → ℝ
  eqn : ∀ a b c d, ∑ s, piece s a b c d = if a=c ∧ b=d then 1 else 0
  r : Fin card → ℕ
  t : Fin card → ℕ
  bound : ∀ s, r s + t s ≤ 2*(m+n)
  row : ∀ s, Nonempty (Factor m n (r s) (piece s))
  col : ∀ s, Nonempty (Factor m n (t s) (fun a b c d => piece s a d c b))

end Thirteen.Cross
