module

public import Thirteen.Forcing
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology NNReal

variable {L : ℕ} (F : Forcing L)

theorem speed_smooth : ContDiff ℝ 1 (Function.uncurry F.speed) := by
  have he := F.eps_pos
  have hl := F.lam_pos
  unfold Function.uncurry Forcing.speed Forcing.pulse Forcing.regular Stage.num Stage.den
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul
  · apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro x; positivity
  · apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro x; positivity

def size (g : Stage) : ℝ := (|g.a|+|g.b|)*(|g.c|+|g.d|)

theorem size_nonneg (g : Stage) : 0 ≤ size g := by unfold size; positivity

theorem affine_bound (a b x : ℝ) :
    |a*x+b| ≤ (|a|+|b|)*max |x| 1 := by
  calc
    _ ≤ |a| * |x| + |b| := by simpa only [abs_mul] using abs_add_le (a*x) b
    _ ≤ |a| * max |x| 1 + |b| * max |x| 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (le_mul_of_one_le_right (abs_nonneg _) (le_max_right _ _))
    _ = _ := by ring

theorem regular_bound (j : Fin L) (x : ℝ) :
    |F.regular j x| ≤ size (F.g j) / F.eps := by
  let g := F.g j
  have he := F.eps_pos
  have hm : (max |x| 1)^2 ≤ 1+x^2 := by
    rcases le_total |x| 1 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h, sq_abs]; linarith
  have hs : |g.num x * g.den x| ≤ size g * (1+x^2) := by
    rw [abs_mul]
    calc
      _ ≤ ((|g.a|+|g.b|)*max |x| 1) * ((|g.c|+|g.d|)*max |x| 1) :=
        mul_le_mul (affine_bound _ _ _) (affine_bound _ _ _) (abs_nonneg _) (by positivity)
      _ = size g * (max |x| 1)^2 := by unfold size; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (size_nonneg _)
  have hd : 0 < g.den x ^ 2 + F.eps * (1+x^2) := by positivity
  unfold Forcing.regular
  rw [abs_div, abs_of_pos hd]
  apply (div_le_div_iff₀ hd he).mpr
  calc
    _ ≤ size g * (1+x^2) * F.eps := mul_le_mul_of_nonneg_right hs he.le
    _ = size g * (F.eps * (1+x^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (size_nonneg _)

theorem speed_bound : ∃ B : ℝ, ∀ t x, |F.speed t x| ≤ B := by
  refine ⟨∑ j, |F.coeff j| / F.lam * (size (F.g j) / F.eps), ?_⟩
  intro t x
  unfold Forcing.speed
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  have hl := F.lam_pos
  rw [abs_mul]
  apply mul_le_mul _ (regular_bound F _ _) (abs_nonneg _) (by positivity)
  unfold Forcing.pulse
  rw [abs_div, abs_of_pos (show 0 < F.lam + _^2 by positivity)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hl (le_add_of_nonneg_right (sq_nonneg _))

theorem speed_periodic {T : ℝ} (hT : F.omega*T = Real.pi) (t x : ℝ) :
    F.speed (T+t) x = F.speed t x := by
  unfold Forcing.speed
  apply Finset.sum_congr rfl
  intro j _
  have he : F.omega*(T+t)-F.phase j = F.omega*t - F.phase j + Real.pi := by
    rw [mul_add, hT]; ring
  simp only [Forcing.pulse, he, Real.sin_add_pi, neg_sq]

end Thirteen.Pulse
