module

public import Thirteen.Classic.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology

/-- A localized stage on the upper excursion of a classical Liénard system. -/
structure Letter where
  Q : Polynomial ℝ
  c : ℝ
  hc : 0 < c
  nonneg : ∀ v : ℝ, 0 ≤ Q.eval v
  tail : ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, v^2 ≤ K * (1 + Q.eval v)

/-- Passage through a polynomial well, at an inlet and an outlet at infinity. -/
def Letter.Pass (g : Letter) (x y : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, Tendsto u atBot (𝓝 x) ∧ Tendsto u atTop (𝓝 y) ∧
    ∀ v, 0 < u v + g.Q.eval v ∧ HasDerivAt u (g.c / (u v + g.Q.eval v)) v

def Passes : List Letter → ℝ → ℝ → Prop
  | [], x, y => x = y
  | g::gs, x, y => ∃ z, g.Pass x z ∧ Passes gs z y

end Thirteen.Classic
