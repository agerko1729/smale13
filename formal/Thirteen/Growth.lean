module

public import Thirteen.Contraction.Main
public import Thirteen.Plane.Growth

@[expose] public section

noncomputable section
namespace Thirteen

theorem large_SPS (C p : ℕ) :
    ∃ k m t R : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧ C*(k*8^m*t)^p < R ∧
      ∃ c b : Fin k → Fin m → Fin t → ℝ,
        Alternates (R := R) (fun i => SPS k m t c b (i.val : ℝ)) :=
  large_SPS_of booleanProducts C p

#print axioms large_SPS

end Thirteen
