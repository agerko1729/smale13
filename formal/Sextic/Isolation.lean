module

public import Sextic.Crossing

@[expose] public section

/-! Isolation for arbitrary polynomial vector fields on the plane. -/
open Set Filter Topology Hilbert16
noncomputable section
namespace Sextic

/-- A nonempty compact invariant section slice cannot be displaced strictly
inward or strictly outward about a missing point. -/
private theorem compact_radius {A : Set ℝ} (hc : IsCompact A) (he : A.Nonempty)
    {P : ℝ → ℝ} (hm : MapsTo P A A) {r : ℝ}
    (hd : (∀ u ∈ A, u ≠ r → |P u - r| < |u - r|) ∨
          (∀ u ∈ A, u ≠ r → |u - r| < |P u - r|)) : r ∈ A := by
  have hcont : ContinuousOn (fun u : ℝ => |u-r|) A :=
    (continuous_id.sub continuous_const).abs.continuousOn
  by_contra! hr
  rcases hd with hd | hd
  · obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn he hcont
    exact (not_lt_of_ge (hmin (hm hu))) (hd u hu (ne_of_mem_of_not_mem hu hr))
  · obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn he hcont
    exact (not_lt_of_ge (hmax (hm hu))) (hd u hu (ne_of_mem_of_not_mem hu hr))

variable {V : Field} {cut r T : ℝ} {z : ℝ → Plane} {P : ℝ → ℝ}

private theorem isolate_of_near (h : Hit V cut r r T z) (hp : HyperbolicAt V cut P r)
    (near : ∀ S : Set ℝ, S ∈ 𝓝 r → ∃ U : Set Plane, IsOpen U ∧ z '' Icc 0 T ⊆ U ∧
      ∀ C, PeriodicOrbit V C → C ⊆ U → ∃ u ∈ S, point u ∈ C) :
    LimitCycle V (z '' Icc 0 T) := by
  obtain ⟨he,v,hd,hv,hret⟩ := hp
  let B : Set ℝ := Icc (r-1) ((r+cut)/2)
  have hB : B ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith [h.incoming])
  have hl : ∀ u ∈ B, u < cut := fun u hu => by
    have := hu.2
    linarith [h.incoming]
  have hevt : ∃ c : ℝ → Prop, (∀ᶠ u in 𝓝 r, u ≠ r → c u) ∧
      ((∀ u, c u → |P u - r| < |u - r|) ∨ (∀ u, c u → |u-r| < |P u-r|)) := by
    rcases radius_dichotomy he hd hv with hh | hh
    · exact ⟨_, hh, Or.inl (fun _ hu => hu)⟩
    · exact ⟨_, hh, Or.inr (fun _ hu => hu)⟩
  obtain ⟨c,hc,hcases⟩ := hevt
  have hgood : ∀ᶠ u in 𝓝 r,
      (∃ τ p, Hit V cut u (P u) τ p) ∧ P u ∈ B ∧ (u ≠ r → c u) := by
    have hretB := hd.continuousAt.preimage_mem_nhds (show B ∈ 𝓝 (P r) by rwa [he])
    filter_upwards [hret, hretB, hc] with u hu hu' hcu
    exact ⟨hu,hu',hcu⟩
  obtain ⟨G, hG, hGo, hrG⟩ := mem_nhds_iff.mp hgood
  let bad : Set Plane := point '' (B ∩ Gᶜ)
  have badc : IsCompact bad :=
    (isCompact_Icc.inter_right hGo.isClosed_compl).image continuous_point
  obtain ⟨U,hu,hU,hit⟩ := near B hB
  refine ⟨h.orbit,U ∩ badᶜ,hu.inter badc.isClosed.isOpen_compl,?_,?_⟩
  · intro x hx
    refine ⟨hU hx,?_⟩
    rintro ⟨u,⟨huB,huG⟩,rfl⟩
    exact huG ((h.only (hl u huB) hx).symm ▸ hrG)
  · intro C hC hsub
    let A : Set ℝ := B ∩ point ⁻¹' C
    have hAc : IsCompact A :=
      isCompact_Icc.inter_right (hC.isCompact.isClosed.preimage continuous_point)
    obtain ⟨u,huB,huC⟩ := hit C hC (fun _ hx => (hsub hx).1)
    have hAn : A.Nonempty := ⟨u,huB,huC⟩
    have hAG : A ⊆ G := by
      intro q hq
      by_contra hg
      exact (hsub hq.2).2 ⟨q,⟨hq.1,hg⟩,rfl⟩
    have hmap : MapsTo P A A := by
      intro q hq
      obtain ⟨⟨τ,p,hh⟩,hb,_⟩ := hG (hAG hq)
      exact ⟨hb,hh.stays hC hq.2⟩
    have hrA : r ∈ A := by
      apply compact_radius hAc hAn hmap
      rcases hcases with hc' | hc'
      · exact Or.inl (fun q hq hn => hc' q ((hG (hAG hq)).2.2 hn))
      · exact Or.inr (fun q hq hn => hc' q ((hG (hAG hq)).2.2 hn))
    by_contra hh
    exact disjoint_left.mp (hC.disjoint_of_ne h.orbit hh) hrA.2 h.mem

/-- Hyperbolic first returns give isolation among all geometric periodic orbits. -/
theorem Hit.limitCycle (h : Hit V cut r r T z) (hp : HyperbolicAt V cut P r) :
    LimitCycle V (z '' Icc 0 T) :=
  isolate_of_near h hp (fun _ hS => near_section h.orbit h.mem h.transverse hS)

theorem HyperbolicAt.exists_cycle (hp : HyperbolicAt V cut P r) :
    ∃ C, LimitCycle V C ∧ point r ∈ C ∧ ∀ u, u < cut → point u ∈ C → u = r := by
  obtain ⟨T,z,hz⟩ := hp.2.choose_spec.2.2.self_of_nhds
  rw [hp.1] at hz
  exact ⟨_,hz.limitCycle hp,hz.mem,fun _ hu hx => hz.only hu hx⟩

theorem HyperbolicAt.below (hp : HyperbolicAt V cut P r) : r < cut := by
  obtain ⟨T,z,hz⟩ := hp.2.choose_spec.2.2.self_of_nhds
  exact hz.incoming

/-- Counts distinct image sets, even when all first returns use the same section. -/
theorem count_returns {ι : Type*} [Fintype ι] (y : ι → ℝ)
    (hy : Function.Injective y)
    (hh : ∀ i, HyperbolicAt V cut P (y i)) :
    (Fintype.card ι : ℕ∞) ≤ (limitCycles V).encard := by
  classical
  choose C hC hm huniq using fun i => (hh i).exists_cycle
  have hi : Function.Injective C := by
    intro i j he
    apply hy
    exact huniq j _ (hh i).below (he ▸ hm i)
  have he : (univ : Set ι).encard ≤ (limitCycles V).encard :=
    Set.encard_le_encard_of_injOn (fun i _ => hC i) hi.injOn
  simpa only [Set.encard_univ, ENat.card_eq_coe_fintype_card] using he

end Sextic
