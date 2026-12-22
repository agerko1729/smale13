module

public import Thirteen.Forcing
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology NNReal

def reg (g : Stage) (e x : ℝ) :=
  g.num x * g.den x / (g.den x ^ 2 + e * (1 + x^2))

theorem reg_zero (g : Stage) {x : ℝ} (h : g.den x ≠ 0) : reg g 0 x = g.vel x := by
  unfold reg Stage.vel
  field_simp
  ring

/-- A continuous scalar flight that misses the poles stays in a compact
    interval with some positive clearance on both sides. -/
theorem clearance {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {U : Set ℝ} (ho : IsOpen U) (hu : MapsTo f (Icc 0 1) U) :
    ∃ (d l v : ℝ), 0 < d ∧ Icc l v ⊆ U ∧
      ∀ t ∈ Icc 0 1, ∀ x, |x-f t| ≤ d → x ∈ Icc l v := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have sub : Icc (f a) (f b) ⊆ U := by
    exact ((isPreconnected_Icc.image f hf).ordConnected.out
      ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩).trans (image_subset_iff.mpr hu)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu ha))
  obtain ⟨q, hq, hq'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu hb))
  let d := min r q / 2
  have pd : 0 < d := by unfold d; positivity
  have dr : d < r := by unfold d; linarith [min_le_left r q]
  have dq : d < q := by unfold d; linarith [min_le_right r q]
  refine ⟨d, f a - d, f b + d, pd, ?_, ?_⟩
  · rintro x ⟨hx, hy⟩
    by_cases lo : x < f a
    · apply hr'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_cases hi : f b < x
    · apply hq'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact sub ⟨le_of_not_gt lo, le_of_not_gt hi⟩
  · intro t ht x hx
    have a' : f a ≤ f t := hmin ht
    have b' : f t ≤ f b := hmax ht
    rw [abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]

theorem reg_near (g : Stage) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Icc 0 1, g.den (f t) ≠ 0) :
    ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧ ∀ t ∈ Icc 0 1, ∀ e ∈ Icc 0 1,
      ∀ x, |x - f t| ≤ d → |reg g e x - g.vel (f t)| ≤ K * (e+|x - f t|) := by
  have ho : IsOpen {x | g.den x ≠ 0} := isOpen_ne_fun (by unfold Stage.den; fun_prop)
    continuous_const
  obtain ⟨d, l, u, pd, ph, he⟩ := clearance hf ho hd
  have h : ContDiffOn ℝ 1 (Function.uncurry (reg g)) (Icc 0 1 ×ˢ Icc l u) := by
    intro x hx
    have e : 0 ≤ x.1 := hx.1.1
    have z : g.den x.2 ≠ 0 := ph hx.2
    unfold Function.uncurry reg
    apply ContDiffWithinAt.div
    · unfold Stage.num Stage.den
      fun_prop
    · unfold Stage.den
      fun_prop
    · positivity
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨d, K, pd, K.coe_nonneg, ?_⟩
  intro t ht e hp x hx
  have a := hK.dist_le_mul (e,x) ⟨hp, he t ht x hx⟩ (0,f t)
    ⟨by simp, he t ht (f t) (by simpa using pd.le)⟩
  simp only [Function.uncurry_apply_pair, reg_zero g (hd t ht), Real.dist_eq, Prod.dist_eq,
      sub_zero, abs_of_nonneg hp.1] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left hp.1))
    K.coe_nonneg)

end Thirteen.Pulse
