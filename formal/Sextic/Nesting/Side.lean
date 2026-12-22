module

public import Sextic.Nesting.Level
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, TwoNests/Geometry/Side.lean. -/

/-!
A cooriented global equation chosen positive outside a large ball.
-/

namespace Sextic.Nesting
noncomputable section

open Set Filter Hilbert16
open scoped Topology

structure Level (V : Field) (C : Set Plane) where
  g : Plane → ℝ
  k : ℝ
  kne : k ≠ 0
  cont : Continuous g
  root : ∀ x, g x = 0 ↔ x ∈ C
  bounded : Bornology.IsBounded {x | g x ≤ 0}
  an : ∀ x ∈ C, AnalyticAt ℝ g x
  oriented : ∀ x ∈ C, ∀ v, fderiv ℝ g x v = k*det₂ (velocity V x) v

variable {V : Field} {C : Set Plane}

lemma level_exists (horb : PeriodicOrbit V C) : Nonempty (Level V C) := by
  obtain ⟨g,hg,hg0,hg'⟩ := horb.global_equation
  obtain ⟨R,hR,hr⟩ := horb.isCompact.isBounded.subset_ball_lt 0 0
  have hd1 : 1 < Module.rank ℝ Plane := by
    rw [←Module.finrank_eq_rank,Module.finrank_pi]
    norm_num
  have hi := isConnected_sphere hd1 (0:Plane) hR.le
  have ho : ∀ x ∈ Metric.sphere (0:Plane) R, g x ≠ 0 := by
    intro x hx h
    have hh := hr ((hg0 _).mp h)
    rw [Metric.mem_ball, Metric.mem_sphere.mp hx] at hh
    exact lt_irrefl _ hh
  obtain ⟨y,hy⟩ := hi.nonempty
  let k := g y
  have hk : k ≠ 0 := ho y hy
  have hpos : ∀ x ∈ Metric.sphere (0:Plane) R, 0 < k*g x := by
    intro x hx
    by_contra! hn
    obtain ⟨w,hw,hw0⟩ := hi.isPreconnected.intermediate_value hx hy
      (show ContinuousOn (fun x => k*g x) _ from (continuous_const.mul hg).continuousOn)
      (show (0:ℝ) ∈ Icc (k*g x) (k*g y) from ⟨hn,mul_self_nonneg _⟩)
    exact mul_ne_zero hk (ho w hw) hw0
  let f := fun x => max (k*g x) (dist x 0 - R)
  have hc : Continuous f :=
    (continuous_const.mul hg).max ((continuous_id.dist continuous_const).sub continuous_const)
  have bound : {x | f x ≤ 0} ⊆ Metric.ball 0 R := by
    intro x hx
    change max (k*g x) (dist x 0 - R) ≤ 0 at hx
    have ha := (max_le_iff.mp hx).2
    have hb : dist x 0 ≤ R := sub_nonpos.mp ha
    apply Metric.mem_ball.mpr
    refine lt_of_le_of_ne hb ?_
    intro e
    exact (not_le_of_gt (hpos x (Metric.mem_sphere.mpr e))) (max_le_iff.mp hx).1
  have loc : ∀ x ∈ C, f =ᶠ[𝓝 x] (fun y => k*g y) := by
    intro x hx
    have h' : dist x 0-R < k*g x := by
      rw [(hg0 _).mpr hx,mul_zero]
      exact sub_neg.mpr (Metric.mem_ball.mp (hr hx))
    have hdist : ContinuousAt (fun z : Plane => dist z 0-R) x := by fun_prop
    have hkg : ContinuousAt (fun z : Plane => k*g z) x := (continuous_const.mul hg).continuousAt
    filter_upwards [hdist.eventually_lt hkg h'] with z hz
    exact max_eq_left hz.le
  have hf0 : ∀ x, f x = 0 ↔ x ∈ C := by
    intro x
    constructor
    · intro he
      have hb := sub_neg.mpr (Metric.mem_ball.mp (bound he.le))
      have hh : k*g x = 0 := by
        rcases le_total (k*g x) (dist x 0-R) with h|h
        · rw [show f x = dist x 0-R from max_eq_right h] at he
          linarith
        · rwa [show f x = k*g x from max_eq_left h] at he
      exact (hg0 _).mp ((mul_eq_zero.mp hh).resolve_left hk)
    · intro hx
      have hh : f x = k*g x := (loc _ hx).self_of_nhds
      rw [hh,(hg0 _).mpr hx,mul_zero]
  have hd (x : Plane) (hx : x ∈ C) : HasFDerivAt f (k • fderiv ℝ g x) x :=
    ((hg' _ hx).1.differentiableAt.hasFDerivAt.const_mul k).congr_of_eventuallyEq (loc _ hx)
  refine ⟨⟨f,k,hk,hc,hf0,Metric.isBounded_ball.subset bound,
    fun x hx => (analyticAt_const.mul (hg' x hx).1).congr (loc x hx).symm,?_⟩⟩
  intro x hx v
  rw [(hd x hx).fderiv,smul_apply,smul_eq_mul,(hg' x hx).2]

end
end Sextic.Nesting
