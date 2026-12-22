module

public import Thirteen.OneEven.Statement
public import Thirteen.Integral.Statement

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven

/-- Integral Liénard primitive with no linear term, a positive
quadratic term and every higher even coefficient zero. -/
def Count (D R : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = D ∧ f.eval 0 = 0 ∧ f.coeff 1 = 0 ∧
    QuadraticEven f ∧ (∀ j, ∃ r : ℤ, f.coeff j = r) ∧
    ∃ C : Fin R → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C

theorem Count.forget {D R : ℕ} : Count D R → ManyInteger D R := by
  rintro ⟨f,hm,hd,h0,h1,_,h⟩
  exact ⟨f,hm,hd,h0,h1,h⟩

theorem Count.rational {D R : ℕ} : Count D R → Many D R := by
  rintro ⟨f,hm,hd,h0,_,hq,hz,h⟩
  refine ⟨f,hm,hd,h0,hq,?_,h⟩
  intro j
  obtain ⟨z,hz⟩ := hz j
  exact ⟨z,by simpa using hz⟩

end Thirteen.Classic.OneEven
