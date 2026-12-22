module

public import Sextic.Orbit.Arc
public import Sextic.DegreeOrdinaryFlow
public import Sextic.Nesting.Implicit
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, Hilbert16/Crossing/Nearest.lean. -/

/-!
# Nearest points on a periodic orbit

In Euclidean distance a minimizing displacement is orthogonal to
the velocity. The orthogonality equation determines the nearest
point analytically near every point of the orbit. A minimal traversal
excludes other candidate points outside the local time chart.
-/

open Set Filter Topology
noncomputable section
namespace Hilbert16

def det₂ (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

open LocalFlow Continuation Sextic.Degree

private def flowFamily (V : Field) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v _ := velocity V
  speed _ q :=
    insertCoord 0 (onCurve (V 0) q) + insertCoord 1 (onCurve (V 1) q)
  speed_apply _ q t := by
    funext i
    fin_cases i <;> simp [insertCoord, velocity, onCurve]
  analytic_speed z :=
    (((insertCoord 0).analyticAt _).comp ((analytic_onCurve (V 0) _).comp analyticAt_snd)).fun_add
      (((insertCoord 1).analyticAt _).comp ((analytic_onCurve (V 1) _).comp analyticAt_snd))

theorem constant_runs (V : Field) (q : State ℝ) : ∃ F, Runs (fun _ => V) F q 0 := by
  obtain ⟨F, ha, hi, he⟩ := (flowFamily V).construct q
  refine ⟨F, hi, ?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

theorem Solves.analyticAt {V : Field} {γ : ℝ → Plane} (hγ : Solves V γ) (t : ℝ) :
    AnalyticAt ℝ γ t := by
  let σ := fun s => γ (s + (t - 1))
  obtain ⟨F,hF,hh⟩ := runs_along (κ := (0:ℝ)) (γ := σ) (show (0:ℝ) ≤ 2 by norm_num)
    (constant_runs V) (fun s _ => hγ.translate (t-1) s)
  have han := (hF.2 1 (by norm_num)).1
  have hline : AnalyticAt ℝ (fun s : ℝ => ((σ 0, (0 : ℝ)), s - (t - 1))) t :=
    analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
  apply (han.comp_of_eq hline (by simp)).congr
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (t - 1) (t + 1) by constructor <;> linarith)]
    with s hs
  have he := hh (show s-(t-1) ∈ Icc 0 2 by constructor <;> linarith [hs.1, hs.2])
  simpa [σ] using he

namespace Crossing

def dot (u v : Plane) := u 0 * v 0 + u 1 * v 1
def sq (v : Plane) := dot v v

lemma sq_pos {v : Plane} (h : v ≠ 0) : 0 < sq v := by
  have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hh
    apply h
    ext i
    fin_cases i <;> simp [hh.1, hh.2]
  rcases hv with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

variable {V : Field} {C : Set Plane} (hc : PeriodicOrbit V C)

include hc in
lemma exists_nearest (x : Plane) : ∃ p ∈ C, ∀ q ∈ C, sq (x - p) ≤ sq (x - q) := by
  have h : Continuous (fun p => sq (x - p)) := by unfold sq dot; fun_prop
  exact hc.isCompact.exists_isMinOn hc.nonempty h.continuousOn

def near (x : Plane) : Plane := (exists_nearest hc x).choose

lemma near_mem (x : Plane) : near hc x ∈ C := (exists_nearest hc x).choose_spec.1

lemma near_le (x : Plane) {p : Plane} (hp : p ∈ C) : sq (x - near hc x) ≤ sq (x - p) :=
  (exists_nearest hc x).choose_spec.2 p hp

lemma near_eq {p : Plane} (hp : p ∈ C) : near hc p = p := by
  by_contra h
  have hn := sq_pos (sub_ne_zero.mpr (Ne.symm h))
  have hl := near_le hc p hp
  simpa [sq, dot] using hn.trans_le hl

lemma normal (x : Plane) : dot (velocity V (near hc x)) (x - near hc x) = 0 := by
  obtain ⟨γ, hγ, _, _, hC⟩ := show PeriodicOrbit V C from hc
  obtain ⟨t, ht⟩ := hC.ge (near_mem hc x)
  have hmin : IsLocalMin (fun s => sq (x - γ s)) t :=
    Eventually.of_forall fun s => by simpa only [ht] using near_le hc x (hC.le (mem_range_self s))
  have hd := hasDerivAt_pi.mp ((hasDerivAt_const t x).sub (hγ t))
  have he := hmin.hasDerivAt_eq_zero (((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1)))
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, ht] at he
  simp only [dot, Pi.sub_apply]
  linarith

lemma chart {p : Plane} (hp : p ∈ C) :
    ∃ (γ : ℝ → Plane) (τ : Plane → ℝ),
      Solves V γ ∧ AnalyticAt ℝ τ p ∧ γ (τ p) = p ∧ near hc =ᶠ[𝓝 p] γ ∘ τ := by
  obtain ⟨γ, hγ, hnc, hper, hC⟩ := show PeriodicOrbit V C from hc
  obtain ⟨T, ⟨⟨hT, hperiod⟩, hmin⟩, _⟩ := hγ.exists_least_period hnc hper
  obtain ⟨t, hval⟩ := hC.symm ▸ hp
  have ha := hγ.analyticAt t
  let v := fun s => velocity V (γ s)
  have hv : AnalyticAt ℝ v t := by
    rw [show v = deriv γ from funext fun s => (hγ s).deriv.symm]
    exact ha.deriv
  let G := fun z : Plane × ℝ => dot (v z.2) (z.1 - γ z.2)
  have hG : AnalyticAt ℝ G (p, t) := by
    have h₁ : AnalyticAt ℝ (fun z : Plane × ℝ => v z.2) (p, t) :=
      hv.comp_of_eq analyticAt_snd rfl
    have h₂ : AnalyticAt ℝ (fun z : Plane × ℝ => z.1 - γ z.2) (p, t) :=
      analyticAt_fst.sub (ha.comp_of_eq analyticAt_snd rfl)
    exact ((analyticAt_pi_iff.mp h₁ 0).mul (analyticAt_pi_iff.mp h₂ 0)).add
      ((analyticAt_pi_iff.mp h₁ 1).mul (analyticAt_pi_iff.mp h₂ 1))
  have hG0 : G (p, t) = 0 := by simp [G, dot, hval]
  have hd : fderiv ℝ G (p, t) (0, 1) = -sq (velocity V p) := by
    have h := hG.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
    have h₁ := hasDerivAt_pi.mp hv.differentiableAt.hasDerivAt
    have h₂ := hasDerivAt_pi.mp ((hasDerivAt_const t p).sub (hγ t))
    rw [h.unique (((h₁ 0).mul (h₂ 0)).add ((h₁ 1).mul (h₂ 1)))]
    simp [v, hval, sq, dot, add_comm]
  have hn := (sq_pos (hc.velocity_ne_zero hp)).ne'
  obtain ⟨τ, hτ, hτp, _, hiff⟩ := Rotation.implicit_graph hG hG0
    (hd.trans_ne (neg_ne_zero.mpr hn))
  refine ⟨γ, τ, hγ, hτ, hτp ▸ hval, ?_⟩
  let s := t - T / 2
  have hrange : γ '' Icc s (s + T) = C := (hperiod.image_Icc hT s).trans hC
  have hpre : ∀ u ∈ Icc s (s + T), γ u = p → u = t := by
    intro u hu he
    rcases lt_trichotomy u t with hlt | heq | hgt
    · have h := hmin ⟨sub_pos.mpr hlt, hγ.periodic_of_eq (hval.trans he.symm)⟩
      dsimp only [s] at hu
      linarith [hu.1]
    · exact heq
    · have h := hmin ⟨sub_pos.mpr hgt, hγ.periodic_of_eq (he.trans hval.symm)⟩
      dsimp only [s] at hu
      linarith [hu.2]
  have hall : ∀ᶠ x in 𝓝 p, ∀ u ∈ Icc s (s + T), γ u = near hc x → u = τ x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    by_cases he : γ u = p
    · have heq := hpre u hu he
      subst u
      filter_upwards [hiff] with b hb he
      exact hb.mp (by simpa only [G, v, he] using normal hc b.1)
    · have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
      have h₁ : Continuous (fun b : Plane × ℝ => sq (b.1 - p)) := by unfold sq dot; fun_prop
      have h₂ : Continuous (fun b : Plane × ℝ => sq (b.1 - γ b.2)) := by unfold sq dot; fun_prop
      have hlt : sq (p - p) < sq (p - γ u) := by
        simpa [sq, dot] using sq_pos (sub_ne_zero.mpr (Ne.symm he))
      filter_upwards [h₁.continuousAt.eventually_lt h₂.continuousAt hlt] with b hb hh
      rw [hh] at hb
      exact ((not_lt_of_ge (near_le hc b.1 hp)) hb).elim
  filter_upwards [hall] with x hx
  obtain ⟨u, hu, he⟩ := hrange.ge (near_mem hc x)
  exact he.symm.trans (congrArg γ (hx u hu he))

end Crossing
end Hilbert16
