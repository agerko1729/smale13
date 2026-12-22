module

public import Sextic.DegreeTime
public import Sextic.DegreeBridge
public import Sextic.DegreeHit

@[expose] public section

/-! Positive time change along a finite arc, preserving the first hit. -/

noncomputable section
namespace Sextic.Degree
open Hilbert16 Set Filter Topology

/-- Extend the positive clock rate by constants at the two endpoints.
Its positive minimum on the interval then bounds the rate globally. -/
theorem finite_clock {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < f t) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ 0 < e T ∧
      ∀ t ∈ Icc 0 T, HasDerivAt e.symm (f t)⁻¹ (e t) := by
  let p := projIcc 0 T hT.le
  let g := fun t => f (p t)
  have hg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (p t).property)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hf
  have hpos := hp u hu
  have hl (t : ℝ) : f u ≤ g t := hm (p t).property
  let F := fun t : ℝ => ∫ s in (0 : ℝ)..t, g s
  have hd (t : ℝ) : HasDerivAt F (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : StrictMono F :=
    strictMono_of_deriv_pos (fun t => (hd t).deriv.symm ▸ hpos.trans_le (hl t))
  have h₀ : F 0 = 0 := by simp [F]
  have ht : 0 < F T := by simpa [h₀] using hi hT
  have hd' (t : ℝ) : HasDerivAt (fun x => F x - x*f u) (g t-f u) t := by
    simpa only [one_mul] using (hd t).fun_sub ((hasDerivAt_id' t).mul_const (f u))
  have hinc : Monotone (fun x => F x - x*f u) :=
    monotone_of_deriv_nonneg (fun t => (hd' t).differentiableAt)
      (fun t => (hd' t).deriv.symm ▸ sub_nonneg.mpr (hl t))
  have hs : Function.Surjective F := by
    intro y
    have heq := div_mul_cancel₀ y hpos.ne'
    rcases le_total 0 y with hy|hy
    · have h := hinc (div_nonneg hy hpos.le)
      apply intermediate_value_univ 0 (y/f u) hc
      constructor <;> linarith
    · have h := hinc (div_nonpos_of_nonpos_of_nonneg hy hpos.le)
      apply intermediate_value_univ (y/f u) 0 hc
      constructor <;> linarith
  let e := hi.orderIsoOfSurjective F hs
  refine ⟨e,h₀,ht,?_⟩
  intro t htime
  have heq : g (e.symm (e t)) = f t := by
    rw [e.symm_apply_apply]
    exact congrArg (fun x : Icc (0:ℝ) T => f x) (projIcc_of_mem hT.le htime)
  rw [← heq]
  exact (hd (e.symm (e t))).of_local_left_inverse e.symm.continuous.continuousAt
    (hpos.trans_le (hl _)).ne' (.of_forall e.apply_symm_apply)

theorem RationalHit.cleared {a : Data} (ha : a.regular) {cut r s T : ℝ} {z : ℝ → Plane}
    (h : RationalHit a cut r s T z) (b : ℕ) :
    ∃ t f, StrictHit (approxField a b 0) cut r s t f := by
  let c := fun x => MvPolynomial.eval x (denominator a)
  have hc : Continuous c := (denominator a).continuous_eval
  have hp (x : Plane) : 0 < c x := denominator_pos ha x
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (h.ode t ht).continuousAt.continuousWithinAt
  obtain ⟨e,he₀,hpT,hd⟩ := finite_clock h.positive
    ((hc.comp_continuousOn hz).inv₀ fun t _ => (hp (z t)).ne')
    (fun t _ => inv_pos.mpr (hp (z t)))
  have he : e.symm 0 = 0 := by simpa [he₀] using e.symm_apply_apply 0
  have hv (x : Plane) : velocity (approxField a b 0) x = c x • rational a x := by
    rw [velocity_approx_zero, cleared_velocity ha]
  have htrans (x : Plane) (hx : rational a x 0 ≠ 0) :
      velocity (approxField a b 0) x 0 ≠ 0 := by
    rw [hv, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (hp _).ne' hx
  have hclear (t : ℝ) (ht : t ∈ Ioo 0 (e T)) :
      (z ∘ e.symm) t 0 ≠ 0 ∨ cut < (z ∘ e.symm) t 1 :=
    h.clearance _ ⟨by simpa [he] using e.symm.strictMono ht.1,
      by simpa using e.symm.strictMono ht.2⟩
  refine ⟨e T,z ∘ e.symm,⟨h.incoming,h.outgoing,htrans _ h.transverse,hpT,
    by simpa [he] using h.start,by simpa using h.finish,?_,?_⟩,
    htrans _ h.finalTransverse,hclear⟩
  · intro t ht
    have ht' : e.symm t ∈ Icc 0 T := ⟨by simpa [he] using e.symm.monotone ht.1,
      by simpa using e.symm.monotone ht.2⟩
    have hd' : HasDerivAt e.symm (c (z (e.symm t))) t := by simpa using hd _ ht'
    rw [hv]
    exact (h.ode _ ht').scomp t hd'
  · intro t ht v hv' heq
    rcases hclear t ht with hx|hy
    · exact hx (congrFun heq 0)
    · rw [heq] at hy
      exact (not_lt_of_ge hv'.le) hy

end Sextic.Degree
