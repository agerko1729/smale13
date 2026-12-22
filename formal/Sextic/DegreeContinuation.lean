module

public import Sextic.Orbit.Disjoint
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/Continuation.lean and Hilbert16/Period/Reach.lean. -/


/-!
# Continuing the local analytic flow along one traversal, §3.3, p. 33

Uniqueness glues two flows on an *open product neighborhood* of a splice.
Continuation along the reference trajectory needs no global existence
hypothesis for the neighboring trajectories.
-/

open Set Filter Topology
namespace Hilbert16

/-- ODE uniqueness on a connected open set of times. -/
theorem eqOn_of_solution {V : Field} {s : Set ℝ} (ho : IsOpen s) (hc : IsPreconnected s)
    {f g : ℝ → Plane} (hf : ∀ t ∈ s, HasDerivAt f (velocity V (f t)) t)
    (hg : ∀ t ∈ s, HasDerivAt g (velocity V (g t)) t)
    {a : ℝ} (ha : a ∈ s) (he : f a = g a) : EqOn f g s := by
  let A := {t ∈ s | f t = g t}
  let B := {t ∈ s | f t ≠ g t}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, heq⟩
    obtain ⟨K, U, hU, hl⟩ := (contDiff_velocity V).locallyLipschitz (f t)
    have hU' : U ∈ 𝓝 (g t) := heq ▸ hU
    have hs : ∀ᶠ x in 𝓝 t, x ∈ s := ho.mem_nhds ht
    have hu : ∀ᶠ x in 𝓝 t, f x ∈ U := (hf t ht).continuousAt.preimage_mem_nhds hU
    have hv : ∀ᶠ x in 𝓝 t, g x ∈ U := (hg t ht).continuousAt.preimage_mem_nhds hU'
    have hfg := ODE_solution_unique_of_eventually (s := fun _ ↦ U)
      (v := fun _ ↦ velocity V) (.of_forall fun _ ↦ hl)
      ((hs.mono hf).and hu) ((hs.mono hg).and hv) heq
    exact hs.and hfg
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht, hn⟩
    have hne := ((hf t ht).continuousAt.sub (hg t ht).continuousAt).eventually_ne
      (sub_ne_zero.mpr hn)
    filter_upwards [ho.mem_nhds ht, hne] with u hu hnu
    exact ⟨hu, sub_ne_zero.mp hnu⟩
  have hab : Disjoint A B := Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.2
  have hsub : s ⊆ A ∪ B := by
    intro t ht
    by_cases h : f t = g t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  exact fun _ ht ↦ (hc.subset_left_of_subset_union hA hB hab hsub ⟨a, ha, ha, he⟩ ht).2

namespace Continuation

private abbrev Param := Plane × ℝ
private abbrev Input := Param × ℝ
private abbrev Flow := Input → Plane

section Family

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev State (P : Type) := Plane × P
abbrev Source (P : Type) := State P × ℝ
abbrev Evolution (P : Type) := Source P → Plane

def ODE (V : P → Field) (F : Evolution P) (q : Source P) : Prop :=
  HasDerivAt (fun s ↦ F (q.1, s)) (velocity (V q.1.2) (F q)) q.2

def Regular (V : P → Field) (F : Evolution P) (q : Source P) : Prop :=
  AnalyticAt ℝ F q ∧ ∀ᶠ z in 𝓝 q, ODE V F z

variable {V : P → Field} {F G : Evolution P} {q : Source P}

lemma Regular.congr (h : Regular V F q) (e : F =ᶠ[𝓝 q] G) : Regular V G q := by
  refine ⟨h.1.congr e, ?_⟩
  filter_upwards [h.2, e.eventually_nhds] with u hu he
  have hc : ContinuousAt (fun s : ℝ ↦ (u.1, s)) u.2 :=
    continuousAt_const.prodMk continuousAt_id
  have he' : (fun s ↦ G (u.1, s)) =ᶠ[𝓝 u.2] (fun s ↦ F (u.1, s)) :=
    hc.eventually (he.mono fun _ hx ↦ hx.symm)
  unfold ODE
  rw [← he.self_of_nhds]
  exact hu.congr_of_eventuallyEq he'

lemma agree_near {b : State P} {x : ℝ}
    (hF : Regular V F (b, x)) (hG : Regular V G (b, x))
    (he : ∀ᶠ u in 𝓝 b, F (u, x) = G (u, x)) : F =ᶠ[𝓝 (b, x)] G := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hF.2.and hG.2)
  have hnear : ∀ᶠ z : Source P in 𝓝 (b, x), dist z (b, x) < δ :=
    Metric.ball_mem_nhds _ hδ
  filter_upwards [hnear, continuous_fst.continuousAt.eventually he] with z hz hez
  rcases z with ⟨u, t⟩
  rw [Prod.dist_eq, max_lt_iff] at hz
  have hboth (s : ℝ) (hs : s ∈ Metric.ball x δ) : ODE V F (u, s) ∧ ODE V G (u, s) :=
    h (by rw [Prod.dist_eq]; exact max_lt hz.1 hs)
  exact eqOn_of_solution (V := V u.2) (f := fun t ↦ F (u, t)) (g := fun t ↦ G (u, t))
    Metric.isOpen_ball (convex_ball x δ).isPreconnected
    (fun s hs ↦ (hboth s hs).1) (fun s hs ↦ (hboth s hs).2)
    (Metric.mem_ball_self hδ) hez hz.2

def restart (F G : Evolution P) (x : ℝ) (z : Source P) : Plane :=
  G ((F (z.1, x), z.1.2), z.2 - x)

lemma restart_regular {b : State P} {t x : ℝ}
    (hF : AnalyticAt ℝ F (b, x)) (hG : Regular V G ((F (b, x), b.2), t - x)) :
    Regular V (restart F G x) (b, t) := by
  let L := fun z : Source P ↦ ((F (z.1, x), z.1.2), z.2 - x)
  have hL : AnalyticAt ℝ L (b, t) := by
    have ha : AnalyticAt ℝ (fun z : Source P ↦ (z.1, x)) (b, t) :=
      analyticAt_fst.prod analyticAt_const
    have hb : AnalyticAt ℝ (fun z : Source P ↦ z.1.2) (b, t) :=
      analyticAt_snd.comp analyticAt_fst
    exact ((hF.comp_of_eq ha rfl).prod hb).prod (analyticAt_snd.sub analyticAt_const)
  refine ⟨hG.1.comp_of_eq hL rfl, ?_⟩
  filter_upwards [hL.continuousAt.eventually hG.2] with z hz
  exact (show HasDerivAt (fun s ↦ G ((F (z.1, x), z.1.2), s))
    (velocity (V z.1.2) (restart F G x z)) (z.2 - x) from hz).comp_sub_const z.2 x

end Family

end Continuation
end Hilbert16

/-!
# Uniform local continuation with coefficient parameters

A flow chart provides analytic dependence on the starting point, the
coefficients and the elapsed time on a neighborhood of a whole
closed interval. Overlapping charts agree near the splice, by ODE
uniqueness. A uniform positive first step exists on any compact set.
-/

open Set Filter Function Topology
noncomputable section
namespace Hilbert16.Continuation

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : P → Field} {b : State P} {F G : Evolution P} {T H : ℝ}

def Runs (V : P → Field) (F : Evolution P) (b : State P) (T : ℝ) : Prop :=
  (∀ᶠ u in 𝓝 b, F (u, 0) = u.1) ∧ ∀ t ∈ Icc 0 T, Regular V F (b, t)

theorem Regular.near {z : Source P} (h : Regular V F z) : ∀ᶠ y in 𝓝 z, Regular V F y :=
  h.1.eventually_analyticAt.and h.2.eventually_nhds

theorem Runs.near (h : Runs V F b T) : ∀ᶠ u in 𝓝 b, Runs V F u T := by
  refine h.1.eventually_nhds.and ?_
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => (h.2 t ht).near

theorem Runs.restrict (h : Runs V F b T) (hH : H ≤ T) : Runs V F b H :=
  ⟨h.1, fun t ht => h.2 t ⟨ht.1, ht.2.trans hH⟩⟩

theorem Runs.agrees (h : Runs V F b T) {γ : ℝ → Plane} (hγ : Solves (V b.2) γ)
    (h0 : γ 0 = b.1) : EqOn (fun t => F (b,t)) γ (Icc 0 T) := by
  intro t ht
  have hall (x : ℝ) (hx : x ∈ Icc 0 T) : ∀ᶠ s in 𝓝 x, ODE V F (b,s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.2 x hx).2
  obtain ⟨l, r, hlr, hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hall 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  obtain ⟨a, u, hau, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hall T ⟨ht.1.trans ht.2, le_rfl⟩)
  have hode : ∀ y ∈ Ioo l u, ODE V F (b,y) := by
    intro y hy
    rcases le_total y 0 with hneg | hpos
    · exact hl ⟨hy.1, hneg.trans_lt hlr.2⟩
    rcases le_total y T with hin | hout
    · exact (h.2 y ⟨hpos, hin⟩).2.self_of_nhds
    · exact hu ⟨hau.1.trans_le hout, hy.2⟩
  exact eqOn_of_solution (V := V b.2) (f := fun y => F (b,y)) isOpen_Ioo isPreconnected_Ioo
    hode (fun y _ => hγ y) ⟨hlr.1, (ht.1.trans ht.2).trans_lt hau.2⟩
    (h.1.self_of_nhds.trans h0.symm) ⟨hlr.1.trans_le ht.1, ht.2.trans_lt hau.2⟩

def next (F : Evolution P) (T : ℝ) (b : State P) := (F (b,T), b.2)

theorem Runs.continuous_next (h : Runs V F b T) (hT : 0 ≤ T) :
    ContinuousAt (next F T) b :=
  ((h.2 T ⟨hT, le_rfl⟩).1.continuousAt.comp_of_eq
    (continuousAt_id.prodMk continuousAt_const) rfl).prodMk continuousAt_snd

theorem Runs.follow (h : Runs V F b T) (k : Runs V G (next F T b) H)
    (hT : 0 ≤ T) (hH : 0 ≤ H) : ∃ L, Runs V L b (T + H) := by
  let R := restart F G T
  have hT' := h.2 T ⟨hT, le_rfl⟩
  have hR (t : ℝ) (ht : t ∈ Icc T (T+H)) : Regular V R (b,t) :=
    restart_regular hT'.1 (k.2 (t-T) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)
  have he : ∀ᶠ u in 𝓝 b, F (u,T) = R (u,T) := by
    filter_upwards [(h.continuous_next hT).eventually k.1] with u hu
    simpa [R, restart, next] using hu.symm
  have hm := agree_near hT' (hR T ⟨le_rfl, le_add_of_nonneg_right hH⟩) he
  let L := fun z : Source P => if z.2 ≤ T then F z else R z
  refine ⟨L, h.1.mono (fun u hu => by simpa [L, hT] using hu), ?_⟩
  intro t ht
  rcases lt_trichotomy t T with hlt | rfl | hgt
  · apply (h.2 t ⟨ht.1, hlt.le⟩).congr
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hlt)] with z hz
    simp [L, hz.le]
  · apply hT'.congr
    filter_upwards [hm] with z hz
    simp [L, hz]
  · apply (hR t ⟨hgt.le, ht.2⟩).congr
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hgt)] with z hz
    simp [L, not_le_of_gt (show T < z.2 from hz)]

theorem Runs.longer (h : Runs V F b 0) : ∃ t > 0, Runs V F b t := by
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), Regular V F (b,s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.2 0 ⟨le_rfl, le_rfl⟩).near
  obtain ⟨l,r,hlr,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨t,ht,ht'⟩ := exists_between hlr.2
  exact ⟨t, ht, h.1, fun s hs => hh ⟨hlr.1.trans_le hs.1, hs.2.trans_lt ht'⟩⟩

theorem uniform_step {K : Set (State P)} (hc : IsCompact K)
    (hl : ∀ b ∈ K, ∃ F, Runs V F b 0) : ∃ t > 0, ∀ b ∈ K, ∃ F, Runs V F b t := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ∈ K, ∃ F, Runs V F b t := by
    apply hc.eventually_forall_of_forall_eventually
    intro b hb
    obtain ⟨F, hF⟩ := hl b hb
    obtain ⟨t, ht, h⟩ := hF.longer
    filter_upwards [continuousAt_snd.eventually h.near, continuousAt_fst.eventually
      (gt_mem_nhds ht)] with z hz he
    exact ⟨F, hz.restrict he.le⟩
  obtain ⟨l, r, hr, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨t, ht, ht'⟩ := exists_between hr.2
  exact ⟨t, ht, he ⟨hr.1.trans ht, ht'⟩⟩

end Hilbert16.Continuation
