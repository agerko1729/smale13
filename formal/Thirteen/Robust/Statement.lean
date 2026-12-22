module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology

abbrev State := Fin 2 → ℝ
abbrev VectorField := Fin 2 → MvPolynomial (Fin 2) ℝ

/-- The geometric image of an entire, nonconstant periodic solution. -/
def PeriodicTrajectory (V : VectorField) (C : Set State) : Prop :=
  ∃ z : ℝ → State,
    (∀ t, HasDerivAt z (fun j => MvPolynomial.eval (z t) (V j)) t) ∧
    (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t+T) = z t) ∧ range z = C

/-- A transverse first return to the lower vertical ray. -/
def FirstReturn (V : VectorField) (y s : ℝ) : Prop :=
  y < 0 ∧ s < 0 ∧ MvPolynomial.eval ![0, y] (V 0) ≠ 0 ∧
  MvPolynomial.eval ![0, s] (V 0) ≠ 0 ∧
  ∃ T : ℝ, ∃ z : ℝ → State, 0 < T ∧ z 0 = ![0, y] ∧ z T = ![0, s] ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (fun j => MvPolynomial.eval (z t) (V j)) t) ∧
    ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ 0 < z t 1

/-- Isolation among all periodic trajectories and a positive Poincaré multiplier
different from one, witnessed by genuine first returns throughout a neighborhood. -/
def HyperbolicCycle (V : VectorField) (C : Set State) : Prop :=
  (PeriodicTrajectory V C ∧ ∃ U : Set State, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicTrajectory V D → D ⊆ U → D = C) ∧
  ∃ y : ℝ, ∃ P : ℝ → ℝ, ∃ a : ℝ, ![0, y] ∈ C ∧ P y = y ∧
    0 < a ∧ a ≠ 1 ∧ HasDerivAt P a y ∧ ∀ᶠ s in 𝓝 y, FirstReturn V s (P s)

/-- The cycles are positive radial graphs over one turn, strictly ordered on
every ray. The index order is from the outermost to the innermost. -/
def Nested {N : ℕ} (C : Fin N → Set State) : Prop :=
  ∃ r : Fin N → ℝ → ℝ,
    (∀ i, ContinuousOn (r i) (Icc 0 (2*Real.pi)) ∧ r i 0 = r i (2*Real.pi) ∧
      (∀ θ ∈ Icc 0 (2*Real.pi), 0 < r i θ) ∧
      C i = (fun θ => ![r i θ * Real.sin θ, -(r i θ * Real.cos θ)]) '' Icc 0 (2*Real.pi)) ∧
    ∀ θ ∈ Icc 0 (2*Real.pi), StrictAnti (fun i => r i θ)

def ManyCycles (d N : ℕ) : Prop :=
  ∃ V : VectorField, (∀ i, (V i).totalDegree = d) ∧
    ∃ C : Fin N → Set State,
      Function.Injective C ∧ (∀ i, HyperbolicCycle V (C i)) ∧ Nested C

def NegativeAnswer : Prop :=
  ∀ A q : ℝ, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ N : ℕ, A*(d : ℝ)^q < N ∧ ManyCycles d N

end Thirteen.Robust
