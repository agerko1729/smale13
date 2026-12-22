module

public import Thirteen.Nest.RationalStatement

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- Integer classical Liénard primitive of exact degree. The constant and
linear coefficients vanish, and the leading coefficient is one. -/
def ManyInteger (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
    (∀ j, ∃ n : ℤ, f.coeff j = n) ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C

theorem ManyInteger.forget {d N : ℕ} : ManyInteger d N → ManyRational d N := by
  rintro ⟨f,hm,hd,h0,_,hq,h⟩
  refine ⟨f,hm,hd,h0,?_,h⟩
  intro j
  obtain ⟨b,hb⟩ := hq j
  exact ⟨b,by simpa using hb⟩

end Thirteen.Classic
