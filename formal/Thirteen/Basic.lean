module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section
namespace Thirteen
open scoped BigOperators

/-- A sum of products of real exponential sums. -/
def SPS (k m t : ℕ) (c b : Fin k → Fin m → Fin t → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ∏ j, ∑ a, c i j a * Real.exp (b i j a * s)

/-- Values at an ordered list of R+1 points exhibit R strict sign changes. -/
def Alternates {R : ℕ} (values : Fin (R+1) → ℝ) : Prop :=
  ∀ i : Fin R, values i.castSucc * values i.succ < 0

/-- One time-one scalar stage with affine numerator and denominator. -/
structure Stage where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Stage.num (g : Stage) (s : ℝ) : ℝ := g.a * s + g.b
def Stage.den (g : Stage) (s : ℝ) : ℝ := g.c * s + g.d
def Stage.vel (g : Stage) (s : ℝ) : ℝ := g.num s / g.den s

/-- A regular flight for a scalar stage. -/
def Stage.Flight (g : Stage) (x y : ℝ) : Prop :=
  ∃ γ : ℝ → ℝ, γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    g.den (γ t) ≠ 0 ∧ HasDerivAt γ (g.vel (γ t)) t

/-- Successive regular flights from a specified inlet to the given outlet. -/
def Flights : List Stage → ℝ → ℝ → Prop
  | [], x, y => x = y
  | g::gs, x, y => ∃ z, g.Flight x z ∧ Flights gs z y

end Thirteen
