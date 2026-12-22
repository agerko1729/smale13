module

public import Thirteen.Universal.Tracking
public import Thirteen.Nest.Nested
public import Thirteen.Robust.Statement

@[expose] public section

noncomputable section
namespace Thirteen.Universal
open Set Filter Topology Hilbert16 Sextic
open scoped NNReal

/- The following elementary orientation criterion is taken from
agerko1729/hilbert-16-sextic, Sextic.GapArc.lean. -/
/-- Positive derivatives at all zeros preclude two distinct zeros. -/
private theorem oriented_zeros {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ d > 0, HasDerivAt f d t) : False := by
  have slope_pos (t : ℝ) (ht : t ∈ Icc a b) (hz : f t = 0) :
      ∀ᶠ u in 𝓝[≠] t, 0 < f u / (u-t) := by
    obtain ⟨d,hp,h⟩ := hd t ht hz
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hp)] with u hu
    simpa only [slope_def_field,hz,sub_zero] using hu
  have hp := (slope_pos a ⟨le_rfl,hab.le⟩ ha).filter_mono (nhdsGT_le_nhdsNE a)
  obtain ⟨u,hu,hu₁,hu₂⟩ := (hp.and ((show ∀ᶠ u in 𝓝[>] a, a < u from self_mem_nhdsWithin).and
    ((gt_mem_nhds hab).filter_mono nhdsWithin_le_nhds))).exists
  have hfu : 0 < f u := (div_pos_iff_of_pos_right (sub_pos.mpr hu₁)).mp hu
  have hc' := hc.mono (Icc_subset_Icc (le_of_lt hu₁) le_rfl)
  let S := Icc u b ∩ f ⁻¹' {0}
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v,⟨⟨huv,hvb⟩,hv⟩,hmin⟩ := hk.exists_isLeast ⟨b,⟨hu₂.le,le_rfl⟩,hb⟩
  change f v = 0 at hv
  have huv' : u < v := lt_of_le_of_ne huv (fun e => hfu.ne' (e ▸ hv))
  have hn := (slope_pos v ⟨hu₁.le.trans huv,hvb⟩ hv).filter_mono (nhdsLT_le_nhdsNE v)
  obtain ⟨w,hw,hw₁,hw₂⟩ := (hn.and ((show ∀ᶠ w in 𝓝[<] v, w < v from self_mem_nhdsWithin).and
    ((lt_mem_nhds huv').filter_mono nhdsWithin_le_nhds))).exists
  have hfw : f w < 0 := by rcases div_pos_iff.mp hw with h|h <;> linarith [h.1,h.2]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hw₂.le
    (hc'.mono (Icc_subset_Icc le_rfl (hw₁.le.trans hvb))) ⟨hfw.le,hfu.le⟩
  exact (not_lt_of_ge (hmin ⟨⟨ht.1,ht.2.trans (hw₁.le.trans hvb)⟩,he⟩)) (ht.2.trans_lt hw₁)

/-- A periodic orbit cannot meet a section twice where the horizontal
velocity has the same nonzero sign throughout the interval. -/
theorem once {V : Hilbert16.Field} {C : Set Plane} (h : PeriodicOrbit V C)
    {r s t a b : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hsg : ∀ u ∈ Ioo a b, 0 < r*velocity V (point u) 0)
    (hsm : point s ∈ C) (htm : point t ∈ C) : s = t := by
  obtain ⟨L⟩ := Nesting.level_exists h
  let G := fun t => (r*L.k) * L.g (point t)
  have hr : r ≠ 0 := by
    intro he
    have hs' := hsg s hs
    rw [he,zero_mul] at hs'
    exact hs'.false
  have he (t : ℝ) : G t = 0 ↔ point t ∈ C := by
    simp [G,L.kne,hr,L.root]
  have hc : Continuous G := continuous_const.mul (L.cont.comp continuous_point)
  have hu {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u < v)
      (hum : point u ∈ C) (hvm : point v ∈ C) : False := by
    apply oriented_zeros huv hc.continuousOn ((he _).mpr hum) ((he _).mpr hvm)
    intro l hl hgl
    have hh := (Nesting.cross_deriv L ((he _).mp hgl)).const_mul (r*L.k)
    have hh' : 0 < (r*L.k)*(L.k*velocity V (point l) 0) := by
      rw [show (r*L.k)*(L.k*velocity V (point l) 0) = L.k^2*(r*velocity V (point l) 0) by ring]
      exact mul_pos (sq_pos_of_ne_zero L.kne) (hsg l ⟨hu.1.trans_le hl.1,hl.2.trans_lt hv.2⟩)
    exact ⟨_,hh',hh⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · exact (hu hs ht hst hsm htm).elim
  · exact hst
  · exact (hu ht hs hst htm hsm).elim

/-- A hyperbolic return excludes other periodic images even if they
are only required to intersect the neighborhood at one point. -/
theorem exclude {V : Hilbert16.Field} {C : Set Plane} (h : PeriodicOrbit V C)
    {r : ℝ} (hm : point r ∈ C) {P : ℝ → ℝ} {d : ℝ} (hf : P r = r)
    (hd : HasDerivAt P d r) (hne : d ≠ 1)
    (hh : ∀ᶠ u in 𝓝 r, ∃ t z, Hit V 0 u (P u) t z) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ D, PeriodicOrbit V D → D ≠ C → Disjoint D U := by
  obtain ⟨_,_,hhit⟩ := hh.self_of_nhds
  have huq : ∀ᶠ u in 𝓝 r, P u = u → u = r := by
    have hh' := (hd.fun_sub (hasDerivAt_id' r)).eventually_ne (c := 0) (sub_ne_zero.mpr hne)
    filter_upwards [eventually_nhdsWithin_iff.mp hh'] with u hu heq
    by_contra he
    exact hu he (sub_eq_zero.mpr heq)
  let e := velocity V (point r) 0
  have hc : Continuous (fun u => e*velocity V (point u) 0) :=
    continuous_const.mul ((continuous_apply 0).comp ((contDiff_velocity V).continuous.comp continuous_point))
  have he : 0 < e*velocity V (point r) 0 := mul_self_pos.mpr hhit.transverse
  obtain ⟨a,b,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.continuousAt.eventually (lt_mem_nhds he))
  have hI := isOpen_Ioo.mem_nhds hr
  have hgood : ∀ᶠ u in 𝓝 r, u ∈ Ioo a b ∧ P u ∈ Ioo a b ∧
      (∃ t z, Hit V 0 u (P u) t z) ∧ (P u = u → u = r) := by
    exact Filter.Eventually.and hI ((hd.continuousAt.eventually (hf.symm ▸ hI)).and (hh.and huq))
  obtain ⟨U,ho,hU,hn⟩ := section_hit h hm hhit.transverse hgood
  refine ⟨U,ho,hU,?_⟩
  intro D hD hDC
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨u,⟨hu,hu',⟨_,_,hret⟩,hfixed⟩,hmem⟩ := hn D hD ⟨p,hp,hp'⟩
  have heq := once hD hu' hu (fun _ ht => hs ht) (hret.stays hD hmem) hmem
  rw [hfixed heq] at hmem
  exact disjoint_left.mp (hD.disjoint_of_ne h hDC) hmem hm

private lemma first_hit {V : Hilbert16.Field} {r s : ℝ} (h : Robust.FirstReturn V r s) :
    ∃ T z, Hit V 0 r s T z := by
  obtain ⟨hr,hs,ht,_,T,z,hp,ha,hb,hode,ho⟩ := h
  refine ⟨T,z,hr,hs,ht,hp,ha,hb,hode,?_⟩
  intro t hu y hy he
  rcases ho t hu with hn|hn
  · exact hn (congrFun he 0)
  · rw [he] at hn
    exact (not_lt_of_ge hy.le) hn

theorem planar_isolation {V : Robust.VectorField} {C : Set Robust.State}
    (h : Robust.HyperbolicCycle V C) :
    ∃ U : Set Robust.State, IsOpen U ∧ C ⊆ U ∧
      ∀ D, Robust.PeriodicTrajectory V D → D ≠ C → Disjoint D U := by
  obtain ⟨⟨hp,_⟩,y,P,d,hm,hf,_,hne,hd,hret⟩ := h
  exact exclude hp hm hf hd hne (hret.mono fun _ hu => first_hit hu)

theorem lienard_isolation {f : Polynomial ℝ} {C : Set Classic.Point}
    (h : Classic.HyperbolicCycle f C) :
    ∃ U : Set Classic.Point, IsOpen U ∧ C ⊆ U ∧
      ∀ D, Classic.PeriodicTrajectory f D → D ≠ C → Disjoint D U := by
  obtain ⟨hc,y,P,d,hm,hf,_,hne,hd,hret⟩ := h
  have hh : ∀ᶠ u in 𝓝 y, ∃ t z, Hit (Classic.classicalField f) 0 u (P u) t z := by
    filter_upwards [hret] with u hu
    apply first_hit
    simp only [Classic.FirstReturn,← Classic.field_eval] at hu
    exact hu
  obtain ⟨U,ho,hc',he⟩ := exclude ((Classic.cycle_eval f C).mpr hc).1 hm hf hd hne hh
  refine ⟨U,ho,hc',fun D hD => he D ?_⟩
  simpa only [PeriodicOrbit,Solves,Classic.field_eval,Classic.PeriodicTrajectory,Function.Periodic] using hD

#print axioms planar_isolation
#print axioms lienard_isolation

end Thirteen.Universal
