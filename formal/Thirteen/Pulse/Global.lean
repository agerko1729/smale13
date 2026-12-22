module

public import Thirteen.Forcing
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology NNReal

/-- A classical scalar solution on a specified time interval. -/
def Arc (v : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt f (v t (f t)) t

variable {v : ℝ → ℝ → ℝ} {T : ℝ} {f g : ℝ → ℝ}

theorem Arc.cont (hf : Arc v f T) : ContinuousOn f (Icc 0 T) :=
  fun t ht => (hf t ht).continuousAt.continuousWithinAt

theorem compact_lip (hv : ContDiff ℝ 1 (Function.uncurry v))
    (p q x r : ℝ) : ∃ K : ℝ≥0, ∀ t ∈ Icc p q,
      LipschitzOnWith K (v t) (Metric.closedBall x r) := by
  obtain ⟨K, hK⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc p q).prod (convex_closedBall x r))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨K, fun t ht => LipschitzOnWith.of_dist_le_mul (fun y hy z hz => ?_)⟩
  simpa [Prod.dist_eq] using hK.dist_le_mul (t,y) ⟨ht, hy⟩ (t,z) ⟨ht, hz⟩

theorem exists_arc (hv : ContDiff ℝ 1 (Function.uncurry v))
    {B : ℝ} (hb : ∀ t x, |v t x| ≤ B) (hT : 0 ≤ T) (x : ℝ) :
    ∃ f, f 0 = x ∧ Arc v f T := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 x)
  let a : ℝ≥0 := ⟨B*(T+1), by positivity⟩
  let b : ℝ≥0 := ⟨B, hB⟩
  let t₀ : Icc (-1 : ℝ) (T+1) := ⟨0, by constructor <;> linarith⟩
  obtain ⟨K, hK⟩ := compact_lip hv (-1) (T+1) x a
  have hp : IsPicardLindelof v t₀ x a 0 b K := by
    refine ⟨hK, ?_, ?_, ?_⟩
    · intro z _
      exact (hv.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro t _ z _
      change ‖v t z‖ ≤ B
      simpa only [Real.norm_eq_abs] using hb t z
    · change B*max (T+1-0) (0 - -1) ≤ B*(T+1)-0
      rw [max_eq_left (by linarith), sub_zero, sub_zero]
  obtain ⟨f,hf,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f, hf, fun t ht => ?_⟩
  have a₁ : -1 < t := by linarith [ht.1]
  have a₂ : t < T+1 := by linarith [ht.2]
  exact (hd t ⟨a₁.le, a₂.le⟩).hasDerivAt (Icc_mem_nhds a₁ a₂)

theorem Arc.ordered (hf : Arc v f T) (hg : Arc v g T)
    (hv : ContDiff ℝ 1 (Function.uncurry v)) (h : f 0 < g 0) :
    ∀ t ∈ Icc 0 T, f t < g t := by
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn hf.cont).isBounded.subset_closedBall 0
  obtain ⟨r', hr'⟩ := (isCompact_Icc.image_of_continuousOn hg.cont).isBounded.subset_closedBall 0
  let B := Metric.closedBall (0 : ℝ) (max r r')
  have bf : MapsTo f (Icc 0 T) B := by
    intro t ht
    exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hr ⟨_, ht, rfl⟩)
  have bg : MapsTo g (Icc 0 T) B := by
    intro t ht
    exact Metric.closedBall_subset_closedBall (le_max_right _ _) (hr' ⟨_, ht, rfl⟩)
  obtain ⟨K, hK⟩ := compact_lip hv 0 T 0 (max r r')
  intro t ht
  by_contra! he
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc ht.1 ((hf.cont.sub hg.cont).mono sub)
    (show 0 ∈ Icc (f 0 - g 0) (f t - g t) from ⟨sub_nonpos.mpr h.le, sub_nonneg.mpr he⟩)
  have su : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc le_rfl (hu.2.trans ht.2)
  have si : Ioc 0 u ⊆ Icc 0 T := fun a ha => su ⟨ha.1.le, ha.2⟩
  have hee := ODE_solution_unique_of_mem_Icc_left (s := fun _ => B)
    (fun a ha => hK a (si ha)) (hf.cont.mono su)
    (fun a ha => (hf a (si ha)).hasDerivWithinAt) (fun _ ha => bf (si ha))
    (hg.cont.mono su) (fun a ha => (hg a (si ha)).hasDerivWithinAt)
    (fun _ ha => bg (si ha)) (sub_eq_zero.mp heq)
  exact h.ne (hee ⟨le_rfl, hu.1⟩)

end Thirteen.Pulse
