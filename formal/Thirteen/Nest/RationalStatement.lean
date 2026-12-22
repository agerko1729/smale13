module

public import Thirteen.Nest.Statement

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- A classical Liénard primitive with rational coefficients and the indicated
number of nested hyperbolic cycles. -/
def ManyRational (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
    (∀ j, ∃ r : ℚ, f.coeff j = r) ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C

theorem ManyRational.forget {d N : ℕ} : ManyRational d N → ManyNestedHyperbolic d N := by
  rintro ⟨f,hm,hd,h0,_,h⟩
  exact ⟨f,hm,hd,h0,h⟩

end Thirteen.Classic
