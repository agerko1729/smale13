module

public import Sextic.NearSection
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

@[expose] public section

/-! Geometric first returns to the lower vertical ray.
The arc and its travel time are actual ODE data in the plane. -/
open Set Filter Topology Hilbert16
noncomputable section
namespace Sextic

theorem injective_point : Function.Injective point := by
  intro x y he
  exact congrFun he 1

theorem continuous_point : Continuous point := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

structure Hit (V : Field) (cut r s T : ℝ) (z : ℝ → Plane) : Prop where
  incoming : r < cut
  outgoing : s < cut
  transverse : velocity V (point r) 0 ≠ 0
  positive : 0 < T
  start : z 0 = point r
  finish : z T = point s
  ode : ∀ t ∈ Icc 0 T, HasDerivAt z (velocity V (z t)) t
  first : ∀ t ∈ Ioo 0 T, ∀ u, u < cut → z t ≠ point u

variable {V : Field} {cut r s T : ℝ} {z : ℝ → Plane}

theorem Hit.orbit (h : Hit V cut r r T z) : PeriodicOrbit V (z '' Icc 0 T) := by
  apply periodicOrbit_of_arc h.positive h.ode (h.finish.trans h.start.symm)
  intro hz
  rw [h.start] at hz
  exact h.transverse (congrFun hz 0)

theorem Hit.mem (h : Hit V cut r s T z) : point r ∈ z '' Icc 0 T :=
  ⟨0, ⟨le_rfl,h.positive.le⟩, h.start⟩

theorem Hit.only (h : Hit V cut r r T z) {u : ℝ} (hu : u < cut)
    (hm : point u ∈ z '' Icc 0 T) : u = r := by
  obtain ⟨t, ⟨ht,ht'⟩, he⟩ := hm
  rcases ht.eq_or_lt with rfl | ht
  · exact injective_point (he.symm.trans h.start)
  rcases ht'.eq_or_lt with rfl | ht'
  · exact injective_point (he.symm.trans h.finish)
  exact (h.first _ ⟨ht,ht'⟩ _ hu he).elim

/-- Adapted from the Gerko project TwoNests.Geometry.Isolation.
ODE uniqueness makes the intersection with the section forward invariant. -/
theorem Hit.stays (h : Hit V cut r s T z) {C : Set Plane} (hC : PeriodicOrbit V C)
    (hx : point r ∈ C) : point s ∈ C := by
  obtain ⟨γ,hγ,_,_,he⟩ := hC
  obtain ⟨b,hb⟩ := (show z 0 ∈ range γ by rwa [he, h.start])
  let f := fun t => γ (t+b)
  have hf : Solves V f := hγ.translate b
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (h.ode t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn f (Icc 0 T) := fun t _ => (hf t).continuousAt.continuousWithinAt
  have hS := (isCompact_Icc.image_of_continuousOn hc).union (isCompact_Icc.image_of_continuousOn hd)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hS.isBounded
  let B := Metric.closedBall (0:Plane) R
  have hn := ((contDiff_velocity V).continuous_fderiv (by simp)).nnnorm
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image hn.continuousOn
  have hl : LipschitzOnWith K (velocity V) B :=
    (convex_closedBall (0:Plane) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (contDiff_velocity V).differentiable (by norm_num) x)
      (fun x hx => hK ⟨x,hx,rfl⟩)
  have hs' : z 0 = f 0 := by simpa [f] using hb.symm
  have hh : EqOn z f (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => velocity V) (s := fun _ => B)
      (fun _ _ => hl) hc (fun x hx => (h.ode x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
      (fun x hx => hR (Or.inl ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩)) hd (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => hR (Or.inr ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩)) hs'
  rw [←h.finish,hh ⟨h.positive.le,le_rfl⟩,←he]
  exact mem_range_self (T+b)

/-- A hyperbolic fixed point contracts or expands every sufficiently short radius. -/
theorem radius_dichotomy {P : ℝ → ℝ} {v : ℝ}
    (he : P r = r) (hd : HasDerivAt P v r) (hv : |v| ≠ 1) :
    (∀ᶠ u in 𝓝 r, u ≠ r → |P u - r| < |u - r|) ∨
    (∀ᶠ u in 𝓝 r, u ≠ r → |u - r| < |P u - r|) := by
  have ha := (hasDerivAt_iff_tendsto_slope.mp hd).abs
  rcases lt_or_gt_of_ne hv with hl | hg
  · left
    have hlt := ha.eventually (gt_mem_nhds hl)
    filter_upwards [eventually_nhdsWithin_iff.mp hlt] with u hu hne
    have hx := hu hne
    rw [slope_def_field, he, abs_div] at hx
    simpa only [one_mul] using (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp hx
  · right
    have hgt := ha.eventually (lt_mem_nhds hg)
    filter_upwards [eventually_nhdsWithin_iff.mp hgt] with u hu hne
    have hx := hu hne
    rw [slope_def_field, he, abs_div] at hx
    simpa only [one_mul] using (lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp hx

/-- Hyperbolicity is expressed by the multiplier of an actual first-return map. -/
def HyperbolicAt (V : Field) (cut : ℝ) (P : ℝ → ℝ) (r : ℝ) : Prop :=
  P r = r ∧ ∃ v : ℝ, HasDerivAt P v r ∧ |v| ≠ 1 ∧
    ∀ᶠ u in 𝓝 r, ∃ T z, Hit V cut u (P u) T z

end Sextic
