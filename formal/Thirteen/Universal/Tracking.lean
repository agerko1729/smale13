module

public import Sextic.NearSection
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Thirteen.Universal
open Set Filter Topology Hilbert16 Sextic
open scoped NNReal

/- Adapted from agerko1729/hilbert-16-sextic, Sextic.NearSection.
A first-exit argument removes the whole-orbit containment premise. -/

private theorem trapped {a b R : ℝ} (f : ℝ → ℝ) (hc : Continuous f) (ha : f a < R)
    (h : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, f u ≤ R) → f t < R) :
    ∀ t ∈ Icc a b, f t < R := by
  intro t ht
  by_contra! he
  let S := Icc a b ∩ f ⁻¹' {R}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.1 hc.continuousOn ⟨ha.le,he⟩
  obtain ⟨v,⟨hv,hv'⟩,hmin⟩ := hk.exists_isLeast ⟨u,⟨hu.1,hu.2.trans ht.2⟩,hu'⟩
  change f v = R at hv'
  apply (not_lt_of_ge hv'.ge)
  apply h v hv
  intro x hx
  by_contra! he'
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hx.1 hc.continuousOn ⟨ha,he'⟩
  exact (hy.2.trans_le hx.2).not_ge (hmin ⟨⟨hy.1.le,(hy.2.le.trans hx.2).trans hv.2⟩,hy'⟩)

/-- Shift the time origin on a nearby periodic orbit so that it follows one
given solution segment in position and velocity. Starting a period before
`a` suffices, independently of the period of the nearby orbit. -/
theorem tracking {V : Field} {γ : ℝ → Plane}
    (hγ : Solves V γ) {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set Plane, IsOpen U ∧ range γ ⊆ U ∧
      ∀ D, PeriodicOrbit V D → (D ∩ U).Nonempty →
        ∃ σ : ℝ → Plane, Solves V σ ∧ range σ ⊆ D ∧
          ∀ t ∈ Icc a b, dist (σ t) (γ t) < ε ∧
            dist (velocity V (σ t)) (velocity V (γ t)) < ε := by
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hrange : γ '' Icc (a - T) a = range γ := by
    simpa only [sub_add_cancel] using hp.image_Icc hT (a - T)
  have hcompact : IsCompact (range γ) := hrange ▸ isCompact_Icc.image hcγ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp hcompact.isBounded
  let B := Metric.closedBall (0 : Plane) (R+ε)
  have hf := ((contDiff_velocity V).continuous_fderiv (by simp)).nnnorm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Plane) (R+ε)).bddAbove_image hf.continuousOn
  have hl : LipschitzOnWith K (velocity V) B :=
    (convex_closedBall (0 : Plane) (R+ε)).lipschitzOnWith_of_nnnorm_fderiv_le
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
  obtain ⟨_,⟨r,rfl⟩,hr,hr'⟩ := hDU
  obtain ⟨s,hs,hstart⟩ := mem_iUnion₂.mp hr'
  let σ : ℝ → Plane := fun t => τ (t + (r-s))
  have hσ : Solves V σ := hτ.translate (r-s)
  have hcσ : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hσs : σ s = τ r := by dsimp [σ]; congr 1; ring
  have hinit : dist (σ s) (γ s) < δ := hσs.symm ▸ hstart
  have hrσ : range σ ⊆ range τ := fun _ ⟨t,ht⟩ => ht ▸ mem_range_self (t + (r-s))
  have hγR (t : ℝ) : dist (γ t) 0 < R := hR (mem_range_self t)
  have hBγ (t : ℝ) : γ t ∈ B := (hγR t).le.trans (le_add_of_nonneg_right he.le)
  have hbnd (u : ℝ) (hu : u ∈ Icc s b) (hstay : ∀ t ∈ Icc s u, σ t ∈ B) :
      dist (σ u) (γ u) < d := by
    have hbound : dist (σ u) (γ u) ≤ dist (σ s) (γ s) * Real.exp (K * (u - s)) :=
      dist_le_of_trajectories_ODE_of_mem (v := fun _ => velocity V) (s := fun _ => B)
        (fun _ _ => hl) hcσ.continuousOn (fun x _ => (hσ x).hasDerivWithinAt)
        (fun x hx => hstay x ⟨hx.1,hx.2.le⟩) hcγ.continuousOn (fun x _ => (hγ x).hasDerivWithinAt)
        (fun x _ => hBγ x) le_rfl u ⟨hu.1,le_rfl⟩
    apply lt_of_le_of_lt hbound
    apply lt_of_le_of_lt _ ((lt_div_iff₀ (Real.exp_pos _)).mp hinit)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub hu.2 hs.1) K.coe_nonneg)) dist_nonneg
  have hstay (u : ℝ) (hu : u ∈ Icc s b) : σ u ∈ B := by
    have hi : dist (σ s) 0 < R+ε := by
      rw [hσs]
      exact lt_add_of_pos_right _ he |>.trans' hr
    have hbound := trapped (b := b) (fun t => dist (σ t) 0) (hcσ.dist continuous_const) hi
    refine (hbound ?_ u hu).le
    intro t ht ht'
    have hdist := (hbnd t ht ht').trans_le hde
    linarith [dist_triangle (σ t) (γ t) (0 : Plane), hγR t]
  refine ⟨σ, hσ, hrσ, ?_⟩
  intro t ht
  have ht' : t ∈ Icc s b := ⟨hs.2.trans ht.1,ht.2⟩
  have hBσ := hstay t ht'
  have hsmall := hbnd t ht' (fun v hv => hstay v ⟨hv.1,hv.2.trans ht.2⟩)
  refine ⟨hsmall.trans_le hde, (hl.dist_le_mul _ hBσ _ (hBγ t)).trans_lt ?_⟩
  have hmul := (lt_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp hsmall
  linarith [dist_nonneg (x := σ t) (y := γ t)]

/-- Every periodic orbit meeting a sufficiently small open neighborhood
of `C` meets the specified neighborhood of its transverse section point. -/
theorem section_hit {V : Field} {C : Set Plane} (hC : PeriodicOrbit V C)
    {r : ℝ} (hx : point r ∈ C) (hn : velocity V (point r) 0 ≠ 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 r) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ D, PeriodicOrbit V D → (D ∩ U).Nonempty → ∃ u ∈ S, point u ∈ D := by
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
  obtain ⟨U, hU, hCU, htrack⟩ := tracking hγ hT hp a b (lt_min hε (half_pos hρ))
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


end Thirteen.Universal
