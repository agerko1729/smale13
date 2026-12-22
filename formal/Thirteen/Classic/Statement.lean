module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

abbrev Point := Fin 2 → ℝ

/-- The classical polynomial Liénard field. -/
def rhs (f : Polynomial ℝ) (z : Point) : Point := ![z 1 - f.eval (z 0), -(z 0)]

def PeriodicTrajectory (f : Polynomial ℝ) (C : Set Point) : Prop :=
  ∃ z : ℝ → Point, (∀ t, HasDerivAt z (rhs f (z t)) t) ∧
    (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t+T) = z t) ∧ range z = C

def IsolatedCycle (f : Polynomial ℝ) (C : Set Point) : Prop :=
  PeriodicTrajectory f C ∧ ∃ U : Set Point, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicTrajectory f D → D ⊆ U → D = C

/-- The primitive is monic of exact degree d and its constant coefficient is zero. -/
def ManyCycles (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ ∀ i, IsolatedCycle f (C i)

/-- Counterexamples at every sufficiently large odd degree. -/
def NegativeAnswer : Prop :=
  ∀ A q : ℝ, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, Odd d →
    ∃ N : ℕ, A*(d : ℝ)^q < N ∧ ManyCycles d N

end Thirteen.Classic
