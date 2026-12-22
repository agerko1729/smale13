module

public import Sextic.DegreeFlow
public import Sextic.Crossing
public import Sextic.LocalBranch

@[expose] public section

/-!
# First-return maps along finite arcs

The open section is a ray. To ensure stable first hits we rule out touches
of its excluded endpoint during the open travel interval. Local implicit
inversion at both endpoints and compactness control all intermediate times.
-/

noncomputable section

namespace Sextic.Degree
open Set Filter Topology Hilbert16 Hilbert16.Continuation

structure StrictHit (V : Field) (cut r s T : ℝ) (z : ℝ → Plane) : Prop
    extends Hit V cut r s T z where
  finalTransverse : velocity V (point s) 0 ≠ 0
  clearance : ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ cut < z t 1

theorem hit_unique {V : Field} {cut r s s' T T' : ℝ} {z z' : ℝ → Plane}
    (h : Hit V cut r s T z) (h' : Hit V cut r s' T' z') : s = s' := by
  have aux {s s' T T' : ℝ} {z z' : ℝ → Plane}
      (h : Hit V cut r s T z) (h' : Hit V cut r s' T' z') (hle : T ≤ T') : s = s' := by
    have eqn := agree_arc h.ode (fun t ht => h'.ode t ⟨ht.1,ht.2.trans hle⟩)
      (h.start.trans h'.start.symm) ⟨h.positive.le,le_rfl⟩
    rcases hle.eq_or_lt with rfl | ht
    · exact injective_point (h.finish.symm.trans (eqn.trans h'.finish))
    · exact (h'.first T ⟨h.positive,ht⟩ s h.outgoing (eqn.symm.trans h.finish)).elim
  rcases le_total T T' with hle | hle
  · exact aux h h' hle
  · exact (aux h' h hle).symm

/-- Canonical ordinate where the forward solution first returns. Its values
outside the return domain are irrelevant. -/
def returnMap (V : Field) (cut r : ℝ) : ℝ := by
  classical
  exact if h : ∃ s T z, Hit V cut r s T z then h.choose else 0

theorem returnMap_eq {V : Field} {cut r s T : ℝ} {z : ℝ → Plane} (h : Hit V cut r s T z) :
    returnMap V cut r = s := by
  have he : ∃ s T z, Hit V cut r s T z := ⟨s,T,z,h⟩
  rw [returnMap,dite_eq_left he]
  obtain ⟨T',z',h'⟩ := he.choose_spec
  exact hit_unique h' h

private lemma smooth_point : ContDiff ℝ ⊤ point := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

private lemma eq_point {x : Plane} (h : x 0 = 0) : x = point (x 1) := by
  funext i
  fin_cases i
  · exact h
  · rfl

/-- Invert the horizontal coordinate along the flow in a neighborhood of an
endpoint. Regularity gives the ODE on an open neighborhood. -/
private theorem hit_time {V : ℝ → Field} {F : Evolution ℝ} {q : State ℝ} {T : ℝ}
    (h : Regular V F (q,T)) (hx : F (q,T) 0 = 0)
    (hv : velocity (V q.2) (F (q,T)) 0 ≠ 0) :
    ∃ H : State ℝ → ℝ, H q = T ∧ ContDiffAt ℝ ⊤ H q ∧
      (∀ᶠ p in 𝓝 q, F (p,H p) 0 = 0 ∧ velocity (V p.2) (F (p,H p)) 0 ≠ 0) ∧
      (∀ᶠ z in 𝓝 (q,T), F z 0 = 0 → z.2 = H z.1) := by
  let f := fun z : Source ℝ => F z 0
  have hf : ContDiffAt ℝ ⊤ f (q,T) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiffAt.comp _ h.1.contDiffAt
  have he {z : Source ℝ} (hz : ODE V F z) :
      Sextic.vertical f z = velocity (V z.1.2) (F z) 0 := (hasDerivAt_pi.mp hz 0).deriv
  have hv' : Sextic.vertical f (q,T) ≠ 0 := by rw [he h.2.self_of_nhds]; exact hv
  obtain ⟨G,hG,hT,hs,huniq⟩ := local_branch hf hv'
  change f (q,T) = 0 at hx
  rw [hx] at hG hT hs
  let H := fun p => G (p,0)
  have hh : ContDiffAt ℝ ⊤ H q := hG.comp q (contDiffAt_id.prodMk contDiffAt_const)
  have hq : H q = T := hT
  have hpair : Tendsto (fun p => (p,H p)) (𝓝 q) (𝓝 (q,T)) :=
    hq ▸ (continuousAt_id.prodMk hh.continuousAt).tendsto
  refine ⟨H,hT,hh,?_,?_⟩
  · have hp : Tendsto (fun p : State ℝ => (p,(0 : ℝ))) (𝓝 q) (𝓝 (q,0)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hp.eventually hs, hpair.eventually h.2] with p he' hp'
    rw [he hp'] at he'
    exact he'
  · filter_upwards [huniq] with p hp h₀
    change f p = 0 at h₀
    rw [h₀] at hp
    exact hp.symm

/-- Normalize travel time to a fixed compact interval. Away from the
endpoints the reference stays off the closed ray. At the endpoints
implicit uniqueness identifies every possible zero. -/
private theorem stable_first {V : ℝ → Field} {F : Evolution ℝ} {q : State ℝ} {T cut : ℝ}
    (hT : 0 < T) (hF : Runs V F q T) {H G : State ℝ → ℝ}
    (hc : ContinuousAt H q) (he : H q = T)
    (hG : ∀ᶠ z in 𝓝 (q,0), F z 0 = 0 → z.2 = G z.1)
    (hH : ∀ᶠ z in 𝓝 (q,T), F z 0 = 0 → z.2 = H z.1)
    (havoid : ∀ t ∈ Ioo 0 T, F (q,t) 0 ≠ 0 ∨ cut < F (q,t) 1) :
    ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc 0 (H p), ODE V F (p,t) ∧
      (F (p,t) 0 = 0 → t = G p ∨ t = H p ∨ cut < F (p,t) 1) := by
  let M := fun z : Source ℝ => (z.1, z.2 * H z.1)
  have hnear : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc (0:ℝ) 1, ODE V F (M (p,t)) ∧
      (F (M (p,t)) 0 = 0 → t*H p = G p ∨ t*H p = H p ∨ cut < F (M (p,t)) 1) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have ht' : t*T ∈ Icc 0 T :=
      ⟨mul_nonneg ht.1 hT.le, by simpa using mul_le_mul_of_nonneg_right ht.2 hT.le⟩
    have hm : ContinuousAt M (q,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hc.comp_of_eq continuousAt_fst rfl))
    have hm' : Tendsto M (𝓝 (q,t)) (𝓝 (q,t*T)) := by
      rw [← he]
      exact hm
    have hf := hF.2 (t*T) ht'
    have hj (j : Fin 2) : ContinuousAt (fun z => F z j) (q,t*T) :=
      (continuous_apply j).continuousAt.comp hf.1.continuousAt
    have hp : ∀ᶠ z in 𝓝 (q,t*T), F z 0 = 0 →
        z.2 = G z.1 ∨ z.2 = H z.1 ∨ cut < F z 1 := by
      rcases ht'.1.eq_or_lt with h | h
      · rw [←h]
        exact hG.mono (fun z hz h₀ => Or.inl (hz h₀))
      rcases ht'.2.eq_or_lt with h' | h'
      · rw [h']
        exact hH.mono (fun z hz h₀ => Or.inr (Or.inl (hz h₀)))
      rcases havoid _ ⟨h,h'⟩ with hx | hy
      · exact ((hj 0).eventually_ne hx).mono (fun z hz he' => (hz he').elim)
      · exact ((hj 1).eventually (lt_mem_nhds hy)).mono (fun z hz _ => Or.inr (Or.inr hz))
    exact hm'.eventually (hf.2.and hp)
  filter_upwards [hnear, hc.eventually (lt_mem_nhds (he.symm ▸ hT))] with p hp hpos t ht
  have hm : t/H p ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
  simpa only [M, div_mul_cancel₀ t hpos.ne'] using hp _ hm

theorem StrictHit.stable {V : ℝ → Field} (hl : ∀ q, ∃ F, Runs V F q 0)
    {κ cut r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (V κ) cut r s T z) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => returnMap (V p.1) cut p.2) (κ,r) ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (κ,r), ∃ t f, StrictHit (V p.1) cut p.2 (returnMap (V p.1) cut p.2) t f := by
  obtain ⟨F,hF,hz⟩ := runs_along h.positive.le hl h.ode
  rw [h.start] at hF hz
  let q := (point r,κ)
  have h₀ : F (q,0) = point r := hF.1.self_of_nhds
  have hT : F (q,T) = point s := (hz ⟨h.positive.le,le_rfl⟩).trans h.finish
  have hA := hF.2 0 ⟨le_rfl,h.positive.le⟩
  have hB := hF.2 T ⟨h.positive.le,le_rfl⟩
  obtain ⟨G,heG,hcG,hg,huG⟩ := hit_time hA (congrFun h₀ 0) (by rw [h₀]; exact h.transverse)
  obtain ⟨H,heH,hcH,hh,huH⟩ := hit_time hB (congrFun hT 0) (by rw [hT]; exact h.finalTransverse)
  have hfirst := stable_first h.positive hF hcH.continuousAt heH huG huH
    (fun t ht => by rw [show F (q,t) = z t from hz ⟨ht.1.le,ht.2.le⟩]; exact h.clearance t ht)
  let A := fun p : ℝ × ℝ => (point p.2,p.1)
  have ha : ContDiff ℝ ⊤ A := (smooth_point.comp contDiff_snd).prodMk contDiff_fst
  have ha' : Tendsto A (𝓝 (κ,r)) (𝓝 q) := ha.continuous.continuousAt
  let P := fun p : ℝ × ℝ => F (A p, H (A p)) 1
  have hP : ContDiffAt ℝ ⊤ P (κ,r) := by
    have hmap : ContDiffAt ℝ ⊤ (fun u : State ℝ => (u,H u)) q :=
      contDiffAt_id.prodMk hcH
    rw [← heH] at hB
    have hf : ContDiffAt ℝ ⊤ (fun u : State ℝ => F (u,H u) 1) (A (κ,r)) :=
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiffAt.comp q
        (hB.1.contDiffAt.comp q hmap)
    exact hf.comp (κ,r) ha.contDiffAt
  have hPs : P (κ,r) = s := by change F (q,H q) 1 = s; rw [heH,hT]; rfl
  have hzero : ∀ᶠ p : ℝ × ℝ in 𝓝 (κ,r), G (A p) = 0 := by
    have hpair : Tendsto (fun p => (A p,(0 : ℝ))) (𝓝 (κ,r)) (𝓝 (q,0)) :=
      ha'.prodMk_nhds tendsto_const_nhds
    filter_upwards [hpair.eventually huG, ha'.eventually hF.1] with p hp hstart
    exact (hp (congrFun hstart 0)).symm
  have hpos := ha'.eventually (hcH.continuousAt.eventually (lt_mem_nhds (heH.symm ▸ h.positive)))
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (κ,r),
      StrictHit (V p.1) cut p.2 (P p) (H (A p)) (fun t => F (A p,t)) := by
    filter_upwards [ha'.eventually hF.1, ha'.eventually hg, ha'.eventually hh, hzero,
      ha'.eventually hfirst, hpos, continuousAt_snd.eventually (gt_mem_nhds h.incoming),
      hP.continuousAt.eventually (gt_mem_nhds (hPs.symm ▸ h.outgoing))]
      with p hi hgo he hgz ht hp hr hs
    have hfin : F (A p,H (A p)) = point (P p) := eq_point he.1
    rw [hgz,hi] at hgo
    rw [hfin] at he
    have haway (t : ℝ) (ht' : t ∈ Ioo 0 (H (A p))) :
        F (A p,t) 0 ≠ 0 ∨ cut < F (A p,t) 1 := by
      by_cases hx : F (A p,t) 0 = 0
      · rcases (ht t ⟨ht'.1.le,ht'.2.le⟩).2 hx with h₁ | h₂ | h₃
        · rw [hgz] at h₁; exact (ht'.1.ne' h₁).elim
        · exact (ht'.2.ne h₂).elim
        · exact Or.inr h₃
      · exact Or.inl hx
    refine ⟨⟨hr,hs,hgo.2,hp,hi,hfin,fun t h => (ht t h).1,?_⟩,he.2,haway⟩
    intro t htime u hu hu'
    rcases haway t htime with hx|hy
    · exact hx (congrFun hu' 0)
    · rw [hu'] at hy
      exact (not_lt_of_ge hu.le) hy
  have he : (fun p : ℝ × ℝ => returnMap (V p.1) cut p.2) =ᶠ[𝓝 (κ,r)] P :=
    hnear.mono (fun p hp => returnMap_eq hp.toHit)
  refine ⟨hP.congr_of_eventuallyEq he, ?_⟩
  filter_upwards [hnear] with p hp
  rw [returnMap_eq hp.toHit]
  exact ⟨_,_,hp⟩

end Sextic.Degree
