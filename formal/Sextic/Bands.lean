module

public import Sextic.Isolation
public import Sextic.Phase

@[expose] public section

/-! Reduction from C¹ estimates on one actual return map to a geometric
count. All indices use the same field, section and return function. -/

open Set Filter Topology Hilbert16
noncomputable section
namespace Sextic

def window (K : ℕ) : Set ℝ := Icc (phaseLeft K) (phaseRight K)

def displacement (P y : ℝ → ℝ) (c : ℝ) (θ : ℝ) : ℝ :=
  c * (P (y θ) - y θ)

theorem simple_return {V : Field} {cut c θ : ℝ} {P y : ℝ → ℝ}
    (hc : c ≠ 0) (hy : DifferentiableAt ℝ y θ)
    (hd : 0 < deriv P (y θ))
    (hh : ∀ᶠ r in 𝓝 (y θ), ∃ T z, Hit V cut r (P r) T z)
    (hz : displacement P y c θ = 0) (hn : deriv (displacement P y c) θ ≠ 0) :
    HyperbolicAt V cut P (y θ) := by
  have hfix : P (y θ) = y θ := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  have hP := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
  refine ⟨hfix,_,hP,?_,hh⟩
  rw [abs_of_pos hd]
  intro h1
  have he := ((hP.comp θ hy.hasDerivAt).sub hy.hasDerivAt).const_mul c
  change HasDerivAt (displacement P y c) _ θ at he
  rw [he.deriv,h1,one_mul,sub_self,mul_zero] at hn
  exact hn rfl

/-- Only first-return arcs and their derivative are required.
No periodicity, fixed points, isolation or counts are assumed here. -/
structure ReturnBands (V : Field) (m K : ℕ) where
  cut : ℝ
  P : ℝ → ℝ
  y : Fin (m-1) → ℝ → ℝ
  c : Fin (m-1) → ℝ
  nonzero : ∀ i, c i ≠ 0
  charts : ∀ i θ, θ ∈ window K → DifferentiableAt ℝ (y i) θ
  separate : ∀ i j θ φ, θ ∈ window K → φ ∈ window K → y i θ = y j φ → i = j ∧ θ = φ
  multiplier : ∀ i θ, θ ∈ window K → 0 < deriv P (y i θ)
  arcs : ∀ i θ, θ ∈ window K → ∀ᶠ r in 𝓝 (y i θ), ∃ T z, Hit V cut r (P r) T z

namespace ReturnBands
variable {V : Field} {m K : ℕ} (F : ReturnBands V m K)

def jump (i : Fin (m-1)) : ℝ → ℝ := displacement F.P (F.y i) (F.c i)

def close (η : ℝ) : Prop :=
  ∀ i, C1CloseOn (window K) (phaseProfile K) (F.jump i) η

/-- The ordinates indexing the hyperbolic fixed points are pairwise distinct. -/
theorem hyperbolic_indices
    (hz : ∀ i, HasSimpleZeros (K-1) (Ioo (phaseLeft K) (phaseRight K)) (F.jump i)) :
    ∃ f : Fin (m-1) × Fin (K-1) → ℝ, Function.Injective f ∧
      ∀ j, HyperbolicAt V F.cut F.P (f j) := by
  classical
  choose z hinj hs using hz
  have hmem (i : Fin (m-1)) (j : Fin (K-1)) : z i j ∈ window K :=
    Ioo_subset_Icc_self (hs i j).1
  refine ⟨fun j => F.y j.1 (z j.1 j.2),?_,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ he
    obtain ⟨rfl,hzz⟩ := F.separate i j _ _ (hmem i u) (hmem j v) he
    rw [hinj i hzz]
  · rintro ⟨i,j⟩
    exact simple_return (F.nonzero i) (F.charts i _ (hmem i j))
      (F.multiplier i _ (hmem i j)) (F.arcs i _ (hmem i j))
      (hs i j).2.1 (hs i j).2.2

end ReturnBands

/-- The tolerance depends only on K. This statement is valid for any field. -/
theorem count_from_bands {K : ℕ} (hK : 3 ≤ K) :
    ∃ η > 0, ∀ (V : Field) (m : ℕ) (F : ReturnBands V m K), F.close η →
      (((m - 1) * (K - 1) : ℕ) : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨η, hp, he⟩ := phase_persistence hK
  refine ⟨η,hp,?_⟩
  intro V m F h
  obtain ⟨f,hi,hf⟩ := F.hyperbolic_indices (fun i => he _ (h i))
  simpa only [Fintype.card_prod, Fintype.card_fin] using count_returns f hi hf

end Sextic
