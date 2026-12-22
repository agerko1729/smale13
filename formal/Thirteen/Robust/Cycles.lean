module

public import Thirteen.Robust.Section

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

namespace Corridor
variable {L : ℕ} {F : Forcing L} {a b T p x : ℝ} (C : Corridor F a b T)

theorem cycle (n : ℕ) (hp : p ∈ Icc 0 1) (hx : x ∈ Ioo a b)
    (he : C.endAt p x = x) (hg : ¬ HasDerivAt (C.displacement p) 0 x) :
    HyperbolicCycle (C.field p n) (C.graph p x) := by
  have hx' := Ioo_subset_Icc_self hx
  have hab := hx'.1.trans hx'.2
  have hW : C.window ∈ 𝓝 (C.coord x) :=
    Icc_mem_nhds (C.coord_mono ⟨le_rfl,hab⟩ hx' hx.1) (C.coord_mono hx' ⟨hab,le_rfl⟩ hx.2)
  obtain ⟨t,f,hh,himg⟩ := C.hit n hp hx'
  rw [he] at hh
  have hfix : C.ret p n (C.coord x) = C.coord x := returnMap_eq hh.toHit
  let d := deriv (C.ret p n) (C.coord x)
  have hd : HasDerivAt (C.ret p n) d (C.coord x) := (analyticReturn hh).differentiableAt.hasDerivAt
  have hp' := C.end_deriv n hp hx he hd
  have hdpos := C.end_deriv_pos hx hp hp'
  have hdne : d ≠ 1 := by
    intro h
    apply hg
    have h' := hp'.fun_sub (hasDerivAt_id' x)
    rw [h, sub_self] at h'
    exact h'
  have huq : ∀ᶠ y in 𝓝 (C.coord x), C.ret p n y = y → y = C.coord x := by
    have h := (hd.fun_sub (hasDerivAt_id' (C.coord x))).eventually_ne
      (c := 0) (sub_ne_zero.mpr hdne)
    filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy he'
    by_contra hne
    exact hy hne (sub_eq_zero.mpr he')
  have hret := C.window_hit n hp hab
  have hc : ContinuousOn (C.ret p n) C.window := by
    intro y hy
    obtain ⟨_,_,h⟩ := hret y hy
    exact (analyticReturn h).continuousAt.continuousWithinAt
  have hlim : LimitCycle (C.field p n) (C.graph p x) := by
    rw [← himg]
    apply isolated_return hh.toHit hW hfix hc (C.ret_mono n hp hab) _ huq
    intro y hy
    obtain ⟨v,g,h⟩ := hret y hy
    exact ⟨v,g,h.toHit⟩
  refine ⟨hlim,C.coord x,C.ret p n,d,himg ▸ hh.mem,hfix,hdpos,hdne,hd,?_⟩
  filter_upwards [hW] with y hy
  obtain ⟨v,g,h⟩ := hret y hy
  exact ⟨h.incoming,h.outgoing,h.transverse,h.finalTransverse,v,g,
    h.positive,h.start,h.finish,h.ode,h.clearance⟩

theorem graphs_injective {R : ℕ} (hp : p ∈ Icc 0 1) {x : Fin R → ℝ} (hm : StrictMono x)
    (hx : ∀ i, x i ∈ Icc a b) (he : ∀ i, C.endAt p (x i) = x i) :
    Function.Injective (fun i => C.graph p (x i)) := by
  intro i j hij
  obtain ⟨_,_,hu,hu'⟩ := C.hit 0 hp (hx i)
  obtain ⟨_,_,hv,hv'⟩ := C.hit 0 hp (hx j)
  rw [he j] at hv
  have hm' := hu.mem
  change C.graph p (x i) = C.graph p (x j) at hij
  rw [hu',hij,← hv'] at hm'
  exact hm.injective (C.coord_mono.injOn (hx i) (hx j) (hv.toHit.only hu.incoming hm'))

theorem many {R d : ℕ} {X : Fin (R+1) → ℝ} (hx : StrictMono X)
    (hi : ∀ i, X i ∈ Icc a b) (ha : Alternates (fun i => C.displacement 0 (X i)))
    (hd : 6*L+3 ≤ d) : ManyCycles d R := by
  obtain ⟨p,hp,hs,hgood⟩ := C.good_parameter X hi ha
  let n := d - (6*L+3)
  let V := C.field p n
  have hV (j : Fin 2) : (V j).totalDegree = d :=
    (degree_padded F C.H p n j).trans (Nat.sub_add_cancel hd)
  have hc : ContinuousOn (C.displacement p) (Icc a b) := (C.end_cont hp).sub continuousOn_id
  have hh (i : Fin R) : ∃ z ∈ Ioo (X i.castSucc) (X i.succ), C.displacement p z = 0 := by
    have hle : X i.castSucc ≤ X i.succ := (hx Fin.castSucc_lt_succ).le
    have hh' := hc.mono (Icc_subset_Icc (hi i.castSucc).1 (hi i.succ).2)
    rcases mul_neg_iff.mp (hs i) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact intermediate_value_Ioo' hle hh' ⟨hv,hu⟩
    · exact intermediate_value_Ioo hle hh' ⟨hu,hv⟩
  choose z hz he using hh
  have hm : StrictMono z := by
    intro i j hij
    have h : i.succ ≤ j.castSucc := hij
    exact ((hz i).2.trans_le (hx.monotone h)).trans (hz j).1
  have hz' (i) : z i ∈ Ioo a b :=
    ⟨(hi i.castSucc).1.trans_lt (hz i).1, (hz i).2.trans_le (hi i.succ).2⟩
  have hz'' (i) := Ioo_subset_Icc_self (hz' i)
  have he' (i) : C.endAt p (z i) = z i := sub_eq_zero.mp (he i)
  exact ⟨V,hV,fun i => C.graph p (z i),C.graphs_injective hp hm hz'' he',
    fun i => C.cycle n hp (hz' i) (he' i) (hgood _ (hz'' i) (he i)),
    C.nested hp hm hz'' he'⟩

end Corridor

theorem traces_many {L R d : ℕ} (F : Forcing L) {X : Fin (R+1) → ℝ}
    (hx : StrictMono X) (hh : F.Traces X) (hd : 6*L+3 ≤ d) : ManyCycles d R := by
  obtain ⟨T,c,w,hT,hper,hw,_,ha⟩ := hh
  obtain ⟨C,hC⟩ := corridor_exists (a := X 0) (b := X (Fin.last R)) (w := w)
    hT hper (fun s hs => ⟨(hw s hs).1,fun t ht => ((hw s hs).2 t ht).2⟩)
  apply C.many hx (fun i => ⟨hx.monotone (Fin.zero_le _),hx.monotone (Fin.le_last _)⟩) _ hd
  simpa only [Corridor.displacement, Corridor.endAt, hC] using ha

end Thirteen.Robust
