module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace Thirteen

/-- Isolated geometric trajectories of an autonomous planar polynomial field.
Both coordinates have exact total degree d. No assumption is made about the
solutions outside the displayed cycles. Isolation is among all nonconstant
periodic solutions, with arbitrary positive periods. -/
def ManyOrbits (d N : ℕ) : Prop :=
  ∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ,
    (∀ j, (V j).totalDegree = d) ∧
    ∃ γ : Fin N → ℝ → Fin 2 → ℝ,
      Function.Injective (fun i => Set.range (γ i)) ∧ ∀ i,
        (∀ t, HasDerivAt (γ i) (fun j => MvPolynomial.eval (γ i t) (V j)) t) ∧
        (∃ t, γ i t ≠ γ i 0) ∧
        (∃ T : ℝ, 0 < T ∧ ∀ t, γ i (t+T) = γ i t) ∧
        ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ Set.range (γ i) ⊆ U ∧
          ∀ z : ℝ → Fin 2 → ℝ,
            (∀ t, HasDerivAt z (fun j => MvPolynomial.eval (z t) (V j)) t) →
            (∃ t, z t ≠ z 0) →
            (∃ T : ℝ, 0 < T ∧ ∀ t, z (t+T) = z t) →
            Set.range z ⊆ U → Set.range z = Set.range (γ i)

/-- A negative answer for Smale's proposed polynomial bound. -/
def NegativeAnswer : Prop :=
  ∀ C q : ℝ, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    ∃ N : ℕ, C * (d : ℝ) ^ q < (N : ℝ) ∧ ManyOrbits d N

end Thirteen
