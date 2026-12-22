module
public import Article
public import Article.Growth
public import Article.Nesting

/-!
Two consequences of exactly the theorem in the distributed proof file.
These do not require another construction of any of the examples.
-/

@[expose] public section
noncomputable section
namespace Smale13.Article

/-- Both answers to Smale's Problem 13, deduced from Theorem 1.1. -/
theorem smale :
    ¬ Thirteen.Smale.GeneralBound ∧ ¬ Thirteen.Smale.LienardBound :=
  smale_of_statement main

/-- The same definition of nesting by bounded complementary components
works in all three conclusions of Theorem 1.1. In the general case the
very same cycles are also strictly ordered radial graphs. -/
theorem with_interiors :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      let b := (d : ℝ) ^ (c * Real.sqrt (Real.log (Real.log d)))
      (∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ, (∀ j, (V j).totalDegree = d) ∧
        ∃ N : ℕ, b < N ∧ ∃ C : Fin N → Set Plane, Function.Injective C ∧
          (∀ i, Hyperbolic (fun z j => MvPolynomial.eval z (V j)) (C i)) ∧
          Radial C ∧ Enclosed C) ∧
      (∃ f, Lienard d b f) ∧
      (Odd d → ∃ f, Lienard d b f ∧
        0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0) := by
  obtain ⟨c, hc, d₀, h₀, h⟩ := main
  refine ⟨c, hc, d₀, h₀, fun d hd => ?_⟩
  obtain ⟨⟨V, hV, N, hN, C, hi, hf, hr⟩, hl⟩ := h d hd
  exact ⟨⟨V, hV, N, hN, C, hi, hf, hr, radial_enclosed hr⟩, hl⟩

#print axioms smale
#print axioms with_interiors

end Smale13.Article
