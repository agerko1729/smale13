module

public import Thirteen.Target
public import Thirteen.Questions
public import Thirteen.OneEven.IntegerStatement
public import Thirteen.Gaussian.Statement
public import Thirteen.Tau.Statement

/-! Independent types of selected theorems. Imports contain only
library code and project statement definitions. -/

@[expose] public section
noncomputable section
namespace Claims

def main : Prop := Smale13.Result
def rates : Prop := Smale13.Quantitative

def planar : Prop := ¬ Thirteen.Smale.GeneralBound
def lienard : Prop := ¬ Thirteen.Smale.LienardBound

def radial : Prop :=
  ∀ x : ℕ, 40 ≤ x → ∀ d : ℕ, 2^(2^(4^(x+6))) ≤ d →
    ∃ N : ℕ, d^(2^(x-34)) < N ∧ Thirteen.Robust.ManyCycles d N

def classical : Prop :=
  ∀ x : ℕ, 40 ≤ x → ∀ d : ℕ, 2^(2^(4^(x+6))) ≤ d →
    ∃ N : ℕ, d^(2^(x-34)) < N ∧ Thirteen.Classic.ManyInteger d N

def quadratic : Prop :=
  ∀ x : ℕ, 46 ≤ x → ∀ d : ℕ, 2^(2^(4^(x+6))) ≤ d → Odd d →
    ∃ N : ℕ, d^(2^(x-46)) < N ∧ Thirteen.Classic.OneEven.Count d N

def gaussian : Prop := Thirteen.Gaussian.ExplicitGaussian
def realRoots : Prop := Thirteen.Tau.RealCounterexamples
def integerCoefficients : Prop := Thirteen.Tau.IntegerCounterexamples

end Claims
