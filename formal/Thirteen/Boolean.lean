module

public import Thirteen.Basic

@[expose] public section

noncomputable section
namespace Thirteen
open scoped BigOperators

/-- Boolean factor sum with undeformed exponential weights. -/
def weighted (V F : Type) [Fintype V] [Fintype F] [DecidableEq V]
    (A : F → (V → Bool) → ℝ) (c b : V → ℝ) (s : ℝ) : ℝ :=
  ∑ x : V → Bool, (∏ f, A f x) * ∏ v, if x v then c v * Real.exp (b v * s) else 1

/-- The incidence and locality assumptions for a table sum. -/
structure SparseIncidence (N C J : ℕ) (V F : Type)
    [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (I : F → Finset V) (A : F → (V → Bool) → ℝ) : Prop where
  size : Fintype.card V ≤ N
  total : ∑ f, (I f).card ≤ C * N
  scope : ∀ f, (I f).card * J ≤ N
  occ : ∀ v, (Finset.univ.filter fun f => v ∈ I f).card * J ≤ N
  depends : ∀ f x y, (∀ v ∈ I f, x v = y v) → A f x = A f y

/-- Goal of the sparse-incidence construction. -/
def BooleanProducts : Prop :=
  ∀ p C : ℕ, ∃ m J n₀ : ℕ, 0 < m ∧
    ∀ N ≥ n₀, ∀ (V F : Type) [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
      (I : F → Finset V) (A : F → (V → Bool) → ℝ),
      SparseIncidence N C J V F I A →
      ∀ c b : V → ℝ, ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ (k * 4^m * t)^p ≤ 2^N ∧
        ∃ a d : Fin k → Fin m → Fin t → ℝ, weighted V F A c b = SPS k m t a d

end Thirteen
