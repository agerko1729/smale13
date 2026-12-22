module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

/-! The entire statement uses only Mathlib. -/

@[expose] public section
noncomputable section
namespace Smale13

abbrev Plane := Fin 2 → ℝ

/-- The image of a nonconstant periodic solution of the autonomous equation. -/
def Orbit (F : Plane → Plane) (C : Set Plane) : Prop :=
  ∃ z : ℝ → Plane, (∀ t, HasDerivAt z (F (z t)) t) ∧
    (∃ t, z t ≠ z 0) ∧ (∃ T : ℝ, 0 < T ∧ ∀ t, z (t + T) = z t) ∧ Set.range z = C

/-- No other periodic orbit meets the neighborhood. -/
def Cycle (F : Plane → Plane) (C : Set Plane) : Prop :=
  Orbit F C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Orbit F D → D ≠ C → Disjoint D U

/-- Count distinct geometric cycles, independently of their parametrizations. -/
def Exceeds (F : Plane → Plane) (b : ℝ) : Prop :=
  ∃ N : ℕ, b < (N : ℝ) ∧ ∃ C : Fin N → Set Plane,
    Function.Injective C ∧ ∀ i, Cycle F (C i)

/-- Each of the two classes has more than A d^q limit cycles, for every
sufficiently large exact degree. The second conclusion includes odd degrees. -/
def Result : Prop :=
  ∀ A q : ℝ, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    (∃ P : Fin 2 → MvPolynomial (Fin 2) ℝ,
      (∀ j, (P j).totalDegree = d) ∧
      Exceeds (fun z j => MvPolynomial.eval z (P j)) (A * (d : ℝ)^q)) ∧
    (∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
      (∀ j, ∃ a : ℤ, f.coeff j = a) ∧
      Exceeds (fun z => ![z 1 - f.eval (z 0), -(z 0)]) (A * (d : ℝ)^q))

/-- Explicit (very large) degree thresholds. Logarithms in the rate are natural. -/
def threshold (x : ℕ) : ℕ := 2^(2^(4^(x+6)))

def rate (d k : ℕ) : ℝ :=
  (d : ℝ) ^ (Real.sqrt (Real.log (Real.log d)) / (2 : ℝ)^k)

/-- A quantitative refinement in both classes and a more restrictive
odd-degree example whose only even term is a positive quadratic. -/
def Quantitative : Prop :=
  (∀ d : ℕ, threshold 40 ≤ d →
    (∃ P : Fin 2 → MvPolynomial (Fin 2) ℝ,
      (∀ j, (P j).totalDegree = d) ∧
      Exceeds (fun z j => MvPolynomial.eval z (P j)) (rate d 41)) ∧
    (∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
      (∀ j, ∃ a : ℤ, f.coeff j = a) ∧
      Exceeds (fun z => ![z 1 - f.eval (z 0), -(z 0)]) (rate d 41))) ∧
  (∀ d : ℕ, threshold 46 ≤ d → Odd d →
    ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
      (∀ j, ∃ a : ℤ, f.coeff j = a) ∧
      (0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0) ∧
      Exceeds (fun z => ![z 1 - f.eval (z 0), -(z 0)]) (rate d 53))

end Smale13
