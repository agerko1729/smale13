module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators

/-- Integer-coefficient counterexamples with distinct positive real roots.
The exponents are the ordinary natural-number degrees of univariate polynomials. -/
def IntegerCounterexamples : Prop :=
  ∀ C p : ℕ, ∃ k m t : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧
    ∃ P : Fin k → Fin m → Polynomial ℤ,
      (∀ i j, (P i j).support.card ≤ t) ∧
      let f := (∑ i, ∏ j, P i j).map (Int.castRingHom ℝ)
      f ≠ 0 ∧ C * (k*m*t)^p < (f.roots.toFinset.filter (fun x => 0 < x)).card

/-- There is no polynomial upper bound on the number of distinct real roots in terms
of the numbers of summands, factors, and monomials in each factor. -/
def RealCounterexamples : Prop :=
  ∀ C p : ℕ, ∃ k m t : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧
    ∃ P : Fin k → Fin m → Polynomial ℝ,
      (∀ i j, (P i j).support.card ≤ t) ∧
      let f := ∑ i, ∏ j, P i j
      f ≠ 0 ∧ C * (k*m*t)^p < f.roots.toFinset.card

end Thirteen.Tau
