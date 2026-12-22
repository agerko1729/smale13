module

public import Thirteen.Robust.Statement
public import Thirteen.Classic.Statement

@[expose] public section

noncomputable section
namespace Thirteen.Smale
open Set

/-- A geometric periodic orbit isolated among all such orbits. -/
def LimitCycle (V : Robust.VectorField) (C : Set Robust.State) : Prop :=
  Robust.PeriodicTrajectory V C ∧ ∃ U : Set Robust.State, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Robust.PeriodicTrajectory V D → D ⊆ U → D = C

/-- Smale's proposed bound for arbitrary pairs of real polynomials.
It must hold on every finite selection of distinct limit cycles.
In particular, there is no assumption of finiteness at a fixed degree. -/
def GeneralBound : Prop :=
  ∃ q : ℝ, ∀ (V : Robust.VectorField) (n : ℕ) (C : Fin n → Set Robust.State),
    Function.Injective C → (∀ i, LimitCycle V (C i)) →
    (n:ℝ) ≤ ((max (V 0).totalDegree (V 1).totalDegree : ℕ) : ℝ) ^ q

/-- Smale's monic Liénard question with leading term x^(2k+1).
Both odd and even powers may occur below the leading term. -/
def LienardBound : Prop :=
  ∃ q : ℝ, ∀ (k : ℕ) (f : Polynomial ℝ) (n : ℕ) (C : Fin n → Set Classic.Point),
    f.natDegree = 2*k+1 → f.Monic → f.eval 0 = 0 →
    Function.Injective C → (∀ i, Classic.IsolatedCycle f (C i)) →
    (n:ℝ) ≤ (f.natDegree:ℝ)^q

end Thirteen.Smale
