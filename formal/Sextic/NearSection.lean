module

public import Sextic.Orbit.Arc
public import Mathlib.Analysis.ODE.Gronwall
public import Sextic.PhasePersistence
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Nearby periodic orbits meet any prescribed neighborhood of a transverse hit. -/

noncomputable section

open Hilbert16 Set Filter Topology

namespace Sextic

def point (r : ℝ) : Plane := ![0, r]

/-- Shift the time origin on a nearby periodic orbit so that it follows one
given solution segment in position and velocity. Starting a period before
`a` suffices, independently of the period of the nearby orbit. -/
theorem periodic_orbit_tracking {V : Field} {γ : ℝ → Plane}
    (hγ : Solves V γ) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set Plane, IsOpen U ∧ range γ ⊆ U ∧
      ∀ D, PeriodicOrbit V D → D ⊆ U →
        ∃ σ : ℝ → Plane, Solves V σ ∧ range σ ⊆ D ∧
          ∀ t ∈ Icc a b, dist (σ t) (γ t) < ε ∧
            dist (velocity V (σ t)) (velocity V (γ t)) < ε := by
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hrange : γ '' Icc (a - T) a = range γ := by
    simpa only [sub_add_cancel] using hp.image_Icc hT (a - T)
  have hcompact : IsCompact (range γ) := hrange ▸ isCompact_Icc.image hcγ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp hcompact.isBounded
  let B := Metric.closedBall (0 : Plane) R
  have hf := ((contDiff_velocity V).continuous_fderiv (by simp)).nnnorm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Plane) R).bddAbove_image hf.continuousOn
  have hl : LipschitzOnWith K (velocity V) B :=
    (convex_closedBall (0 : Plane) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (contDiff_velocity V).differentiable (by norm_num) x)
      (fun x hx => hK ⟨x, hx, rfl⟩)
  let d := ε / ((K : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  have hde : d ≤ ε := div_le_self he.le (by linarith [K.coe_nonneg])
  let δ := d / Real.exp (K * (b - (a - T)))
  have hδ : 0 < δ := div_pos hd (Real.exp_pos _)
  let U := Metric.ball (0 : Plane) R ∩ ⋃ s ∈ Icc (a - T) a, Metric.ball (γ s) δ
  refine ⟨U, Metric.isOpen_ball.inter (isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => Metric.isOpen_ball), ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hrange.symm ▸ hx
    exact ⟨hR (mem_range_self s), mem_iUnion_of_mem s
      (mem_iUnion_of_mem hs (Metric.mem_ball_self hδ))⟩
  intro D hD hDU
  obtain ⟨τ, hτ, _, _, rfl⟩ := hD
  obtain ⟨s, hs, hstart⟩ := mem_iUnion₂.mp (hDU (mem_range_self 0)).2
  let σ : ℝ → Plane := fun t => τ (t + -s)
  have hσ : Solves V σ := hτ.translate (-s)
  have hcσ : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hinit : dist (σ s) (γ s) < δ := by simpa [σ, Metric.mem_ball] using hstart
  have hrσ : range σ ⊆ range τ := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self (t + -s)
  have hBσ (t : ℝ) : σ t ∈ B :=
    Metric.ball_subset_closedBall (hDU (hrσ (mem_range_self t))).1
  have hBγ (t : ℝ) : γ t ∈ B := Metric.ball_subset_closedBall (hR (mem_range_self t))
  refine ⟨σ, hσ, hrσ, ?_⟩
  intro t ht
  have hbound : dist (σ t) (γ t) ≤ dist (σ s) (γ s) * Real.exp (K * (t - s)) :=
    dist_le_of_trajectories_ODE_of_mem (v := fun _ => velocity V) (s := fun _ => B)
      (fun _ _ => hl) hcσ.continuousOn (fun x _ => (hσ x).hasDerivWithinAt)
      (fun x _ => hBσ x) hcγ.continuousOn (fun x _ => (hγ x).hasDerivWithinAt)
      (fun x _ => hBγ x) le_rfl t ⟨hs.2.trans ht.1, ht.2⟩
  have hsmall : dist (σ t) (γ t) < d := by
    apply lt_of_le_of_lt hbound
    apply lt_of_le_of_lt _ ((lt_div_iff₀ (Real.exp_pos _)).mp hinit)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hs.1) K.coe_nonneg)) dist_nonneg
  refine ⟨hsmall.trans_le hde, (hl.dist_le_mul _ (hBσ t) _ (hBγ t)).trans_lt ?_⟩
  have hmul := (lt_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp hsmall
  linarith [dist_nonneg (x := σ t) (y := γ t)]

/-- Every periodic orbit contained in a sufficiently small open neighborhood
of `C` meets the specified neighborhood of its transverse section point. -/
theorem near_section {V : Field} {C : Set Plane} (hC : PeriodicOrbit V C)
    {r : ℝ} (hx : point r ∈ C) (hn : velocity V (point r) 0 ≠ 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 r) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ D, PeriodicOrbit V D → D ⊆ U → ∃ u ∈ S, point u ∈ D := by
  obtain ⟨γ, hγ, _, ⟨T, hT, hp⟩, rfl⟩ := hC
  obtain ⟨t₀, hr⟩ := hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hS
  have hg : {t | dist (γ t 1) r < ρ / 2} ∈ 𝓝 t₀ := by
    have hh := (hasDerivAt_pi.mp (hγ t₀) 1).continuousAt
    exact hh.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show γ t₀ 1 ∈ Metric.ball r (ρ / 2) by simp [hr, point, hρ]))
  have hzero : γ t₀ 0 = 0 := by simp [hr, point]
  have hd : deriv (fun t => γ t 0) t₀ ≠ 0 := by
    rw [(hasDerivAt_pi.mp (hγ t₀) 0).deriv, hr]
    exact hn
  have hc : ContinuousAt (deriv (fun t => γ t 0)) t₀ := by
    rw [funext fun t => (hasDerivAt_pi.mp (hγ t) 0).deriv]
    exact ((continuous_apply 0).comp (contDiff_velocity V).continuous).continuousAt.comp
      (hγ t₀).continuousAt
  obtain ⟨a, b, ε, _, hseg, hε, hhit⟩ := simple_zero_interval hg hzero hd hc
  obtain ⟨U, hU, hCU, htrack⟩ := periodic_orbit_tracking hγ hT hp a b (lt_min hε (half_pos hρ))
  refine ⟨U, hU, hCU, ?_⟩
  intro D hD hDU
  obtain ⟨σ, hσ, hσD, hcl⟩ := htrack D hD hDU
  have hclose : C1CloseOn (Icc a b) (fun t => γ t 0) (fun t => σ t 0) ε := by
    intro t ht
    rw [(hasDerivAt_pi.mp (hσ t) 0).deriv, (hasDerivAt_pi.mp (hγ t) 0).deriv]
    exact ⟨(dist_le_pi_dist _ _ 0).trans_lt ((hcl t ht).1.trans_le (min_le_left _ _)),
      (dist_le_pi_dist _ _ 0).trans_lt ((hcl t ht).2.trans_le (min_le_left _ _))⟩
  obtain ⟨t, ht, hz, _⟩ := hhit _ hclose
  have hmem := Ioo_subset_Icc_self ht
  have hold : dist (γ t 1) r < ρ / 2 := hseg hmem
  have herr : dist (σ t 1) (γ t 1) < ρ / 2 :=
    (dist_le_pi_dist _ _ 1).trans_lt ((hcl t hmem).1.trans_le (min_le_right _ _))
  have hpos : σ t 1 ∈ Metric.ball r ρ := by
    rw [Metric.mem_ball]
    linarith [dist_triangle (σ t 1) (γ t 1) r]
  have hpoint : point (σ t 1) = σ t := by
    funext i
    fin_cases i
    · exact hz.symm
    · rfl
  exact ⟨σ t 1, hsub hpos, hpoint.symm ▸ hσD (mem_range_self t)⟩

end Sextic
