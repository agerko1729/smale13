module

public import Thirteen.Classic.Count

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

structure Signals (f : Polynomial ℝ) {R : ℕ} (a b : ℝ) (x : Fin (R+1) → ℝ) : Prop where
  hits : ∀ u ∈ Icc a b, ∃ s T z, StrictHit (classicalField f) 0 u s T z
  monotone : MonotoneOn (returnMap (classicalField f) 0) (Icc a b)
  ordered : StrictMono x
  interval : ∀ i, x i ∈ Icc a b
  signs : Alternates (fun i => returnMap (classicalField f) 0 (x i) - x i)

/-- Paired half-excursions give strict first returns. Reversing the samples
accounts for the central inversion used in the monic normalization. -/
theorem paired_signals {F : Polynomial ℝ} {μ w : ℝ} {R : ℕ}
    (hμ : 0 < μ) (hw : 0 < w) (hp : Paired F μ R) :
    ∃ a b : ℝ, ∃ x : Fin (R+1) → ℝ, Signals (normalized F μ w) a b x := by
  obtain ⟨a,b,U,W,X,hc,hu,hv,he,hx,hin,hsg⟩ := hp
  have hab : a ≤ b := (hin 0).1.trans (hin 0).2
  let V := classicalField (normalized F μ w)
  let P := returnMap V 0
  let u := fun s => axis F μ w (U s)
  let v := fun s => axis F μ w (W s)
  let J := Icc (u b) (u a)
  have huc : ContinuousOn u (Icc a b) := (axis_cont F μ w).comp_continuousOn hc
  have hua : StrictAntiOn u (Icc a b) := fun _ h _ h' hh => axis_anti F hμ hw (hu h h' hh)
  have hva : StrictAntiOn v (Icc a b) := fun _ h _ h' hh => axis_anti F hμ hw (hv h h' hh)
  have hcover : J ⊆ u '' Icc a b := intermediate_value_Icc' hab huc
  have hhit {s : ℝ} (hs : s ∈ Icc a b) : ∃ t z, StrictHit V 0 (u s) (v s) t z := by
    obtain ⟨l,h,h'⟩ := he s hs
    exact paired_hit hμ hw h h'
  have hP {s : ℝ} (hs : s ∈ Icc a b) : P (u s) = v s := by
    obtain ⟨_,_,h⟩ := hhit hs
    exact returnMap_eq h.toHit
  have hret : ∀ y ∈ J, ∃ s t z, StrictHit V 0 y s t z := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := hcover hy
    exact ⟨_,hhit hs⟩
  have hmono : MonotoneOn P J := by
    intro r hr s hs hrs
    obtain ⟨x,hx',rfl⟩ := hcover hr
    obtain ⟨y,hy',rfl⟩ := hcover hs
    rw [hP hx',hP hy']
    exact hva.antitoneOn hy' hx' (le_of_not_gt fun h => not_lt_of_ge hrs (hua hx' hy' h))
  let Y := fun i : Fin (R+1) => u (X i.rev)
  have hym : StrictMono Y := fun _ _ h => hua (hin _) (hin _) (hx (Fin.rev_lt_rev.mpr h))
  have hyj (i : Fin (R+1)) : Y i ∈ J :=
    ⟨hua.antitoneOn (hin _) ⟨hab,le_rfl⟩ (hin _).2,
      hua.antitoneOn ⟨le_rfl,hab⟩ (hin _) (hin _).1⟩
  have hd (i : Fin (R+1)) :
      P (Y i) - Y i = (U (X i.rev) - W (X i.rev)) / (w*Real.sqrt μ) := by
    unfold Y
    rw [hP (hin _)]
    dsimp only [u,v,axis]
    ring
  have ha : Alternates (fun i => P (Y i) - Y i) := by
    intro i
    dsimp only
    rw [hd,hd,Fin.rev_succ,Fin.rev_castSucc,div_mul_div_comm,mul_comm (_ - _) (_ - _)]
    exact div_neg_of_neg_of_pos (hsg i.rev) (by positivity)
  exact ⟨_,_,Y,hret,hmono,hym,hyj,ha⟩

private theorem alternating_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hs : f a * f b < 0) :
    ∃ r ∈ Ioo a b, f r = 0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact intermediate_value_Ioo' hab hc ⟨hb,ha⟩
  · exact intermediate_value_Ioo hab hc ⟨ha,hb⟩

theorem ordered_fixed_returns {V : Hilbert16.Field} {a b cut : ℝ}
    (hret : ∀ u ∈ Icc a b, ∃ s T z, StrictHit V cut u s T z)
    (hm : MonotoneOn (returnMap V cut) (Icc a b))
    {R : ℕ} (x : Fin (R+1) → ℝ) (hx : StrictMono x) (hin : ∀ i, x i ∈ Icc a b)
    (ha : Alternates (fun i => returnMap V cut (x i) - x i)) :
    ∃ y : Fin R → ℝ, ∃ C : Fin R → Set Plane, StrictMono y ∧ Function.Injective C ∧
      ∀ i, y i ∈ Ioo a b ∧ returnMap V cut (y i) = y i ∧
        LimitCycle V (C i) ∧ C i ∩ (point '' Iio cut) = {point (y i)} := by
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
        ∃ C, LimitCycle V C ∧ P r = r ∧ point r ∈ C ∧ ∀ u, u < cut → point u ∈ C → u = r := by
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
      he',hh.mem,fun _ hu hq => hh.only hu hq⟩
  choose y hy hl C hC heq hmem huniq using horb
  have hym : StrictMono y := by
    intro i j hij
    have leij : i.succ ≤ j.castSucc := hij
    exact ((hy i).2.trans_le (hx.monotone leij)).trans (hy j).1
  have hi : Function.Injective C := by
    intro i j he
    apply hym.injective
    exact huniq j _ (hl i) (he ▸ hmem i)
  refine ⟨y,C,hym,hi,fun i => ⟨⟨(hin _).1.trans_lt (hy i).1,
    (hy i).2.trans_le (hin _).2⟩,heq i,hC i,?_⟩⟩
  apply Subset.antisymm
  · rintro p ⟨hc,r,hr,rfl⟩
    rw [huniq i _ hr hc]
    exact mem_singleton _
  · exact singleton_subset_iff.mpr ⟨hmem i,_,hl i,rfl⟩

end Thirteen.Classic
