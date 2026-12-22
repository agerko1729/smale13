module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {I E : Type}

abbrev Weights (I E : Type) := I → I → E → ℕ

/-- Each vertex reads the two ends of every incident channel separately. -/
abbrev States (w : Weights I E) (i : I) :=
  ((j : I) → (e : E) → Nat.Partition (w i j e)) ×
  ((j : I) → (e : E) → Nat.Partition (w j i e))

abbrev Tables (w : Weights I E) := (i : I) → States w i → ℝ → ℝ

variable [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

def value (w : Weights I E) (T : Tables w) (s : ℝ) : ℝ :=
  ∑ x : ((i : I) → States w i), (∏ i, T i (x i) s) *
    ∏ i, ∏ j, ∏ e, if (x i).1 j e = (x j).2 i e then 1 else 0

def energy (w : Weights I E) : ℕ := ∑ i, ∑ j, ∑ e, w i j e

end Thirteen.Clique
