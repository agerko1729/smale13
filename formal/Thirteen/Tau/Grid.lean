module

public import Thirteen.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators
open Filter Topology

def roundInt (N : ℕ) (x : ℝ) : ℤ := ⌊x * ((N : ℝ)+1)⌋

def grid (N : ℕ) (x : ℝ) : ℝ := (roundInt N x : ℝ) / ((N : ℝ)+1)

theorem tendsto_grid (x : ℝ) : Tendsto (fun N => grid N x) atTop (𝓝 x) := by
  have hlo : Tendsto (fun N : ℕ => x - 1/((N : ℝ)+1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro N
    have h : 0 < (N : ℝ) + 1 := by positivity
    apply (le_div_iff₀ h).mpr
    rw [sub_mul, div_mul_cancel₀ _ h.ne']
    exact sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le
  · intro N
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

def rounded {k m t : ℕ} (N : ℕ) (c : Fin k → Fin m → Fin t → ℝ)
    (i : Fin k) (j : Fin m) (a : Fin t) : ℝ := grid N (c i j a)

theorem tendsto_rounded {k m t : ℕ} (c b : Fin k → Fin m → Fin t → ℝ) (s : ℝ) :
    Tendsto (fun N => SPS k m t (rounded N c) (rounded N b) s)
      atTop (𝓝 (SPS k m t c b s)) := by
  unfold SPS rounded
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetProd
  intro j _
  apply tendsto_finsetSum
  intro a _
  exact (tendsto_grid _).mul
    ((Real.continuous_exp.tendsto _).comp ((tendsto_grid _).mul_const s))

/-- One common denominator works at every adjacent pair of sample points. -/
theorem sample_grid {k m t R : ℕ} (c b : Fin k → Fin m → Fin t → ℝ)
    (x : Fin (R+1) → ℝ) (hs : Alternates (fun i => SPS k m t c b (x i))) :
    ∃ N : ℕ, Alternates (fun i => SPS k m t (rounded N c) (rounded N b) (x i)) := by
  have he : ∀ᶠ N : ℕ in atTop,
      Alternates (fun i => SPS k m t (rounded N c) (rounded N b) (x i)) := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_rounded c b (x i.castSucc)).mul
      (tendsto_rounded c b (x i.succ))).eventually_lt tendsto_const_nhds (hs i)
  exact he.exists

end Thirteen.Tau
