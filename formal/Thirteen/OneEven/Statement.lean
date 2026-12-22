module

public import Thirteen.Nest.RationalStatement

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven

/-- The only even term of the Liénard primitive is a positive quadratic. -/
def QuadraticEven (f : Polynomial ℝ) : Prop :=
  0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0

def Many (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧ QuadraticEven f ∧
    (∀ j, ∃ r : ℚ, f.coeff j = r) ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C

theorem Many.forget {d N : ℕ} : Many d N → ManyRational d N := by
  rintro ⟨f,hm,hd,h0,_,h⟩
  exact ⟨f,hm,hd,h0,h⟩

end Thirteen.Classic.OneEven
