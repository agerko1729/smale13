module

public import Thirteen.Tuning.Pairing
public import Thirteen.Factory.Main

@[expose] public section

noncomputable section
namespace Thirteen.Classic

/-- Finite sign changes between two positive scalar words can be closed
along paired excursions of one Liénard polynomial. -/
theorem realize_two_words {D m J R : ℕ} (hD : Odd D) (hd : 100*(m+3)*(J+1) ≤ D)
    (w₁ w₂ : List Letter) (h₁ : w₁.length ≤ J) (h₂ : w₂.length ≤ J)
    (dg₁ : ∀ g ∈ w₁, g.Q.natDegree ≤ m) (dg₂ : ∀ g ∈ w₂, g.Q.natDegree ≤ m)
    (X A B : Fin (R+1) → ℝ) (hx : StrictMono X) (hp : 0 < X 0)
    (ha : ∀ i, Passes w₁ (X i) (A i)) (hb : ∀ i, Passes w₂ (X i) (B i))
    (hs : Alternates (fun i => A i - B i)) :
    ∃ F : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ F.natDegree = D ∧ 0 < F.leadingCoeff ∧ Paired F μ R := by
  obtain ⟨H⟩ := Tuning.make_factory hD hd w₁ w₂ h₁ h₂ dg₁ dg₂
  exact H.pair hx hp ha hb hs

#print axioms realize_two_words

end Thirteen.Classic
