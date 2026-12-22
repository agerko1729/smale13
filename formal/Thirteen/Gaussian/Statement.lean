module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


/-- The Gaussian polynomial with all denominators cleared. -/
def polynomial (n : ℕ) : Polynomial ℤ :=
  ∑ j : Fin (2^n), Polynomial.monomial j.val
    ((-1)^j.val * 4^((2^n-1)^2-j.val^2))

def realPolynomial (n : ℕ) := (polynomial n).map (Int.castRingHom ℝ)

/-- All degree-many roots are simple, real and strictly positive. -/
def PositiveSimple (n : ℕ) : Prop :=
  let f := realPolynomial n
  f ≠ 0 ∧ f.natDegree = 2^n-1 ∧ f.roots.card = 2^n-1 ∧ f.roots.Nodup ∧
    ∀ u ∈ f.roots, 0 < u

/-- A common positive scalar clears denominators from the sparse factors. -/
def SparseProducts (n x : ℕ) : Prop :=
  let m := 8*2^x
  ∃ k t A : ℕ, 0 < k ∧ 0 < t ∧ 0 < A ∧ (k*4^m*t)^(2^x) ≤ 2^(100*n) ∧
    ∃ P : Fin k → Fin m → Polynomial ℤ, (∀ i j, (P i j).support.card ≤ t) ∧
      ∑ i, ∏ j, P i j = Polynomial.C (A : ℤ) * polynomial n

def ExplicitGaussian : Prop :=
  ∀ x h : ℕ, 10 ≤ x → 100*2^19*x^2*4^x ≤ h →
    let n := 8*16^h
    SparseProducts n x ∧ PositiveSimple n

end
end Thirteen.Gaussian
