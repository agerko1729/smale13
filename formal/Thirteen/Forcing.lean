module

public import Thirteen.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
namespace Thirteen
open Set

/-- Rational angular weights and globally regularized stage velocities. -/
structure Forcing (L : ℕ) where
  g : Fin L → Stage
  phase : Fin L → ℝ
  coeff : Fin L → ℝ
  eps : ℝ
  lam : ℝ
  omega : ℝ
  eps_pos : 0 < eps
  lam_pos : 0 < lam
  omega_pos : 0 < omega

namespace Forcing
variable {L : ℕ} (F : Forcing L)

def pulse (j : Fin L) (t : ℝ) : ℝ :=
  F.coeff j / (F.lam + Real.sin (F.omega*t - F.phase j)^2)

def regular (j : Fin L) (s : ℝ) : ℝ :=
  (F.g j).num s * (F.g j).den s / ((F.g j).den s ^ 2 + F.eps * (1 + s^2))

def speed (t s : ℝ) : ℝ := ∑ j, F.pulse j t * F.regular j s

/-- A complete revolution from every label between the two extreme samples.
The upper bound leaves space for embedding the orbits away from radius zero. -/
def Traces {R : ℕ} (X : Fin (R+1) → ℝ) : Prop :=
  ∃ T b : ℝ, ∃ u : ℝ → ℝ → ℝ, 0 < T ∧ F.omega*T = 2*Real.pi ∧
    (∀ s ∈ Icc (X 0) (X (Fin.last R)), u s 0 = s ∧
      ∀ t ∈ Icc 0 T, u s t < b ∧ HasDerivAt (u s) (F.speed t (u s t)) t) ∧
    StrictMonoOn (fun s => u s T) (Icc (X 0) (X (Fin.last R))) ∧
    Alternates (fun i => u (X i) T - X i)

end Forcing
end Thirteen
