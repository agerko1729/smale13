module

public import Thirteen.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- A lower ordinate as a function of the squared horizontal distance divided by two. -/
structure Lower (μ T : ℝ) (P L : ℝ → ℝ) : Prop where
  cont : ContinuousOn L (Icc 0 T)
  peak : L T = P T
  below : ∀ t ∈ Ico 0 T, L t < P t
  deriv : ∀ t ∈ Ioo 0 T, HasDerivAt L (μ / (P t - L t)) t

/-- An upper ordinate in the same coordinate. -/
structure Upper (μ T : ℝ) (P U : ℝ → ℝ) : Prop where
  cont : ContinuousOn U (Icc 0 T)
  peak : U T = P T
  above : ∀ t ∈ Ico 0 T, P t < U t
  deriv : ∀ t ∈ Ioo 0 T, HasDerivAt U (-μ / (U t - P t)) t

/-- The profile on a half-plane uses sign +1 on the right and −1 on the left. -/
def profile (F : Polynomial ℝ) (σ : ℝ) (t : ℝ) := F.eval (σ * Real.sqrt (2*t))

/-- Ordinates on the upper and lower rays of one excursion. -/
def Excursion (F : Polynomial ℝ) (μ σ u l : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ U L : ℝ → ℝ, Upper μ T (profile F σ) U ∧
    Lower μ T (profile F σ) L ∧ U 0 = u ∧ L 0 = l

/-- A band of excursions paired along the negative vertical ray. -/
def Paired (F : Polynomial ℝ) (μ : ℝ) (R : ℕ) : Prop :=
  ∃ a b : ℝ, ∃ U V : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ,
    ContinuousOn U (Icc a b) ∧ StrictMonoOn U (Icc a b) ∧ StrictMonoOn V (Icc a b) ∧
    (∀ s ∈ Icc a b, ∃ l, Excursion F μ 1 (U s) l ∧ Excursion F μ (-1) (V s) l) ∧
    StrictMono X ∧ (∀ i, X i ∈ Icc a b) ∧ Alternates (fun i => U (X i) - V (X i))

end Thirteen.Classic
