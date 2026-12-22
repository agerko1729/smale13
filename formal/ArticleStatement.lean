module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Connected.Basic

/-!
Complete statement of Theorem 1.1 using only Mathlib. The three conclusions
have a common exponent constant and threshold. In each conclusion the
same family of curves has the return, isolation and nesting properties.
-/

@[expose] public section
noncomputable section
namespace Smale13.Article

open Set Filter Topology

abbrev Plane := Fin 2 → ℝ

/-- The image of a nonconstant periodic solution of the autonomous equation. -/
def Orbit (F : Plane → Plane) (C : Set Plane) : Prop :=
  ∃ z : ℝ → Plane, (∀ t, HasDerivAt z (F (z t)) t) ∧
    (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t + T) = z t) ∧ Set.range z = C

/-- No other periodic orbit meets the neighborhood. -/
def Cycle (F : Plane → Plane) (C : Set Plane) : Prop :=
  Orbit F C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Orbit F D → D ≠ C → Disjoint D U

/-- The cycles are positive radial graphs over one turn, strictly ordered on
every ray. The index order is from the outermost to the innermost. -/
def Radial {N : ℕ} (C : Fin N → Set Plane) : Prop :=
  ∃ r : Fin N → ℝ → ℝ,
    (∀ i, ContinuousOn (r i) (Icc 0 (2*Real.pi)) ∧ r i 0 = r i (2*Real.pi) ∧
      (∀ θ ∈ Icc 0 (2*Real.pi), 0 < r i θ) ∧
      C i = (fun θ => ![r i θ * Real.sin θ, -(r i θ * Real.cos θ)]) '' Icc 0 (2*Real.pi)) ∧
    ∀ θ ∈ Icc 0 (2*Real.pi), StrictAnti (fun i => r i θ)

/-- Union of the bounded components of the complement. -/
def Inside (C : Set Plane) : Set Plane :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

/-- Each curve has one bounded complementary component containing the origin.
The curves and their interiors are strictly nested, outermost first. -/
def Enclosed {N : ℕ} (C : Fin N → Set Plane) : Prop :=
  (∀ i, 0 ∈ Inside (C i) ∧ connectedComponentIn (C i)ᶜ 0 = Inside (C i)) ∧
  (∀ i j, i < j → C j ∪ Inside (C j) ⊆ Inside (C i))

/-- A first return to the negative vertical ray. The last clause
excludes a return at any intermediate time. -/
def Returns (F : Plane → Plane) (y s : ℝ) : Prop :=
  y < 0 ∧ s < 0 ∧ F ![0, y] 0 ≠ 0 ∧ F ![0, s] 0 ≠ 0 ∧
  ∃ T : ℝ, ∃ z : ℝ → Plane, 0 < T ∧ z 0 = ![0, y] ∧ z T = ![0, s] ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivAt z (F (z t)) t) ∧
    ∀ t ∈ Set.Ioo 0 T, z t 0 ≠ 0 ∨ 0 < z t 1

/-- Strong isolation and hyperbolicity of a geometric cycle. -/
def Hyperbolic (F : Plane → Plane) (C : Set Plane) : Prop :=
  Cycle F C ∧
  ∃ y : ℝ, ∃ P : ℝ → ℝ, ∃ a : ℝ, ![0, y] ∈ C ∧ P y = y ∧
    0 < a ∧ a ≠ 1 ∧ HasDerivAt P a y ∧ ∀ᶠ s in 𝓝 y, Returns F s (P s)

/-- The nest in the general case is a family of strictly ordered radial graphs. -/
def Planar (d : ℕ) (b : ℝ) : Prop :=
  ∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ, (∀ j, (V j).totalDegree = d) ∧
    ∃ N : ℕ, b < N ∧ ∃ C : Fin N → Set Plane, Function.Injective C ∧
      (∀ i, Hyperbolic (fun z j => MvPolynomial.eval z (V j)) (C i)) ∧
      Radial C

/-- For classical systems the nest is described by bounded complementary components. -/
def Lienard (d : ℕ) (b : ℝ) (f : Polynomial ℝ) : Prop :=
  f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
  (∀ j, ∃ a : ℤ, f.coeff j = a) ∧
  ∃ N : ℕ, b < N ∧ ∃ C : Fin N → Set Plane, Function.Injective C ∧
    (∀ i, Hyperbolic (fun z => ![z 1 - f.eval (z 0), -(z 0)]) (C i)) ∧
    Enclosed C

/-- Both classes, with the additional coefficient restriction in odd degrees. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    let b := (d : ℝ) ^ (c * Real.sqrt (Real.log (Real.log d)))
    Planar d b ∧ (∃ f, Lienard d b f) ∧
    (Odd d → ∃ f, Lienard d b f ∧
      0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0)

end Smale13.Article
