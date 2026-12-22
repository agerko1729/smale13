module

public import Thirteen.Basic
public import Sextic.DegreeOrdinaryFlow
public import Sextic.DegreeHit
public import Sextic.Isolation
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

open Hilbert16.LocalFlow Hilbert16.Continuation

/- Constant-family specialization of agerko1729/hilbert-16-sextic,
   DegreeOrdinaryFlow.lean and DegreeHit.lean. -/
private def fixedFamily (V : Hilbert16.Field) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v _ := velocity V
  speed _ q := insertCoord 0 (onCurve (V 0) q) + insertCoord 1 (onCurve (V 1) q)
  speed_apply _ q t := by
    funext i
    fin_cases i <;> simp [insertCoord, velocity, onCurve]
  analytic_speed z := by
    have hc (i : Fin 2) : AnalyticAt ℝ (fun w : (State ℝ × ℝ) × Curve =>
        insertCoord i (onCurve (V i) w.2)) z :=
      ((insertCoord i).analyticAt _).comp ((analytic_onCurve (V i) _).comp analyticAt_snd)
    exact (hc 0).fun_add (hc 1)

private theorem fixedLocal (V : Hilbert16.Field) (q : State ℝ) :
    ∃ F, Runs (fun _ : ℝ => V) F q 0 := by
  obtain ⟨F, ha, hi, he⟩ := (fixedFamily V).construct q
  refine ⟨F, hi, ?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

theorem analyticReturn {V : Hilbert16.Field} {cut r s T : ℝ} {z : ℝ → Plane}
    (h : StrictHit V cut r s T z) : AnalyticAt ℝ (returnMap V cut) r := by
  have hp := (StrictHit.stable (κ := 0) (fixedLocal V) h).1
  have hg : ContDiffAt ℝ ⊤ (fun x : ℝ => ((0 : ℝ),x)) r :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hp.comp r hg).analyticAt

private theorem compact_fixed {A : Set ℝ} (hc : IsCompact A) (he : A.Nonempty)
    {P : ℝ → ℝ} (hp : ContinuousOn P A) (hm : MonotoneOn P A) (hs : MapsTo P A A) :
    ∃ r ∈ A, P r = r := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let B : Set A := {a | (a : ℝ) ≤ P a}
  have hbc : IsCompact B := (isClosed_le continuous_subtype_val hp.domRestrict).isCompact
  obtain ⟨u, hu, hmin⟩ := hc.exists_isLeast he
  have hbn : B.Nonempty := ⟨⟨u,hu⟩, hmin (hs hu)⟩
  obtain ⟨v, hv, hmax⟩ := hbc.exists_isMaxOn hbn continuous_subtype_val.continuousOn
  have hv' : (⟨P v,hs v.2⟩ : A) ∈ B := hm v.2 (hs v.2) hv
  exact ⟨v, v.2, le_antisymm (hmax hv') hv⟩

/-- Isolation from a locally monotone, isolated fixed point. The compact
section-slice argument adapts Sextic.Isolation.isolate_of_near. -/
theorem isolated_return {V : Hilbert16.Field} {cut r T : ℝ} {z : ℝ → Plane}
    (h : Hit V cut r r T z) {D : Set ℝ} (hD : D ∈ 𝓝 r) {P : ℝ → ℝ}
    (he : P r = r) (hp : ContinuousOn P D) (hm : MonotoneOn P D)
    (hret : ∀ u ∈ D, ∃ t f, Hit V cut u (P u) t f)
    (huq : ∀ᶠ u in 𝓝 r, P u = u → u = r) :
    LimitCycle V (z '' Icc 0 T) := by
  let B : Set ℝ := Icc (r-1) ((r+cut)/2)
  have hB : B ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith [h.incoming])
  have hl : ∀ u ∈ B, u < cut := fun u hu => by
    have := hu.2
    linarith [h.incoming]
  have hgood : ∀ᶠ u in 𝓝 r, u ∈ D ∧ P u ∈ B ∧ (P u = u → u = r) := by
    have hretB := (hp.continuousAt hD).preimage_mem_nhds (show B ∈ 𝓝 (P r) by rwa [he])
    filter_upwards [hD, hretB, huq] with u hu hu' hcu
    exact ⟨hu,hu',hcu⟩
  obtain ⟨G, hG, hGo, hrG⟩ := mem_nhds_iff.mp hgood
  let bad : Set Plane := point '' (B ∩ Gᶜ)
  have badc : IsCompact bad :=
    (isCompact_Icc.inter_right hGo.isClosed_compl).image continuous_point
  obtain ⟨U,hu,hU,hit⟩ := near_section h.orbit h.mem h.transverse hB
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
    have hAD : A ⊆ D := fun _ hq => (hG (hAG hq)).1
    have hmap : MapsTo P A A := by
      intro q hq
      obtain ⟨τ,p,hh⟩ := hret q (hAD hq)
      exact ⟨(hG (hAG hq)).2.1,hh.stays hC hq.2⟩
    obtain ⟨a,ha,hfix⟩ := compact_fixed hAc hAn (hp.mono hAD) (hm.mono hAD) hmap
    have hrA : r ∈ A := (hG (hAG ha)).2.2 hfix ▸ ha
    by_contra hh
    exact disjoint_left.mp (hC.disjoint_of_ne h.orbit hh) hrA.2 h.mem

private theorem alternating_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hs : f a * f b < 0) :
    ∃ r ∈ Ioo a b, f r = 0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact intermediate_value_Ioo' hab hc ⟨hb,ha⟩
  · exact intermediate_value_Ioo hab hc ⟨ha,hb⟩

theorem count_sign_returns {V : Hilbert16.Field} {a b cut : ℝ}
    (hret : ∀ u ∈ Icc a b, ∃ s T z, StrictHit V cut u s T z)
    (hm : MonotoneOn (returnMap V cut) (Icc a b))
    {R : ℕ} (x : Fin (R+1) → ℝ) (hx : StrictMono x) (hin : ∀ i, x i ∈ Icc a b)
    (ha : Alternates (fun i => returnMap V cut (x i) - x i)) :
    (R : ℕ∞) ≤ (limitCycles V).encard := by
  classical
  let P := returnMap V cut
  let f := fun u => P u - u
  have hP : AnalyticOnNhd ℝ P (Icc a b) := by
    intro u hu
    obtain ⟨s,T,z,hh⟩ := hret u hu
    exact analyticReturn hh
  have hf : AnalyticOnNhd ℝ f (Icc a b) := hP.sub analyticOnNhd_id
  have hP' : ∀ u ∈ Icc a b, ∃ T z, Hit V cut u (P u) T z := by
    intro u hu
    obtain ⟨s,T,z,hh⟩ := hret u hu
    change ∃ T z, Hit V cut u (returnMap V cut u) T z
    rw [returnMap_eq hh.toHit]
    exact ⟨T,z,hh.toHit⟩
  have horb (i : Fin R) :
      ∃ r ∈ Ioo (x i.castSucc) (x i.succ), r < cut ∧
        ∃ C, LimitCycle V C ∧ point r ∈ C ∧ ∀ u, u < cut → point u ∈ C → u = r := by
    have hab : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    have hsub := Icc_subset_Icc (hin i.castSucc).1 (hin i.succ).2
    obtain ⟨r,hr,he⟩ := alternating_zero hab.le (hf.continuousOn.mono hsub) (ha i)
    have he' : P r = r := sub_eq_zero.mp he
    have hr' := hsub ⟨hr.1.le,hr.2.le⟩
    obtain ⟨T,z,hh⟩ := hP' r hr'
    rw [he'] at hh
    have hD : Icc a b ∈ 𝓝 r := Icc_mem_nhds
      (lt_of_le_of_lt (hin i.castSucc).1 hr.1) (lt_of_lt_of_le hr.2 (hin i.succ).2)
    have huq : ∀ᶠ u in 𝓝 r, P u = u → u = r := by
      rcases (hf _ hr').eventually_eq_zero_or_eventually_ne_zero with h | h
      · have hevery := hf.eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const isPreconnected_Icc hr' h
        have e : f (x i.castSucc) = 0 := hevery (hin i.castSucc)
        have hs : f (x i.castSucc) * f (x i.succ) < 0 := ha i
        simp [e] at hs
      · filter_upwards [eventually_nhdsWithin_iff.mp h] with u hu heq
        by_contra hn
        exact hu hn (sub_eq_zero.mpr heq)
    exact ⟨r,hr,hh.incoming,_, isolated_return hh hD he' hP.continuousOn hm hP' huq,
      hh.mem,fun _ hu hq => hh.only hu hq⟩
  choose y hy hl C hC hmem huniq using horb
  have hym : StrictMono y := by
    intro i j hij
    have leij : i.succ ≤ j.castSucc := hij
    exact ((hy i).2.trans_le (hx.monotone leij)).trans (hy j).1
  have hi : Function.Injective C := by
    intro i j he
    apply hym.injective
    exact huniq j _ (hl i) (he ▸ hmem i)
  have he : (univ : Set (Fin R)).encard ≤ (limitCycles V).encard :=
    Set.encard_le_encard_of_injOn (fun i _ => hC i) hi.injOn
  simpa only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using he

end Thirteen
