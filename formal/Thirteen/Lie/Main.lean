module

public import Thirteen.Lie.Contact
public import Thirteen.Lie.Samples

@[expose] public section

noncomputable section
namespace Thirteen

/-- Realize the strict signs of a Lie expression by comparing two positive
words. Each order unit of the grammar uses two orders of the width parameter. -/
theorem realize_positive {Q r L R : ℕ} {f : ℝ → ℝ} (hf : Sums.Built Q r L f)
    (X : Fin (R+1) → ℝ) (ha : Alternates (fun i => f (X i))) :
    ∃ U V : List Classic.Letter, U.length ≤ L ∧ V.length ≤ L ∧
      (∀ g ∈ U, g.Q.natDegree ≤ Q) ∧ (∀ g ∈ V, g.Q.natDegree ≤ Q) ∧
      ∃ A B : Fin (R+1) → ℝ,
        (∀ i, Classic.Passes U (Real.exp (X i)) (A i)) ∧
        (∀ i, Classic.Passes V (Real.exp (X i)) (B i)) ∧
        Alternates (fun i => A i - B i) := by
  have h (n : ℕ) : Lie.Makes Q (n+1) r L f := Lie.makes_of Lie.Stage.atom hf
  have hr := (h 0).1
  have k := h (2*r-1)
  rw [show 2*r-1+1 = 2*r by omega] at k
  exact k.samples X ha

end Thirteen
