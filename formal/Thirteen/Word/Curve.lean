module

public import Thirteen.Word.Approx

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter Set
open scoped Topology

/-- An increasing bijection extending v exp(v) from the positive ray. -/
def rise (v : ℝ) : ℝ := v * Real.exp (max v 0)

@[simp] theorem rise_zero : rise 0 = 0 := by simp [rise]

theorem rise_pos {v : ℝ} (hv : 0 < v) : rise v = v * Real.exp v := by
  simp [rise, max_eq_left hv.le]

theorem rise_cont : Continuous rise := by unfold rise; fun_prop

theorem rise_mono : StrictMono rise := by
  intro x y h
  by_cases hx : 0 ≤ x
  · unfold rise
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h (Real.exp_pos _))
    apply mul_le_mul_of_nonneg_left _ (hx.trans h.le)
    exact Real.exp_le_exp.mpr (max_le_max_right 0 h.le)
  have hx' := le_of_not_ge hx
  rw [show rise x = x by simp [rise, max_eq_right hx']]
  by_cases hy : y ≤ 0
  · simpa [rise, max_eq_right hy] using h
  · exact lt_of_le_of_lt hx' (mul_pos (lt_of_not_ge hy) (Real.exp_pos _))

theorem rise_onto : Function.Surjective rise := by
  intro y
  by_cases hy : y ≤ 0
  · exact ⟨y, by simp [rise, max_eq_right hy]⟩
  have h : 0 < y := lt_of_not_ge hy
  have hh : y ≤ rise y := by
    rw [rise_pos h]
    exact le_mul_of_one_le_right h.le (Real.one_le_exp h.le)
  obtain ⟨x, _, he⟩ := intermediate_value_Icc h.le rise_cont.continuousOn
    (show y ∈ Icc (rise 0) (rise y) from ⟨by simpa using h.le, hh⟩)
  exact ⟨x, he⟩

def fall : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective rise rise_mono rise_onto).symm

@[simp] theorem rise_fall (x : ℝ) : rise (fall x) = x := fall.symm_apply_apply x
@[simp] theorem fall_rise (x : ℝ) : fall (rise x) = x := fall.apply_symm_apply x
@[simp] theorem fall_zero : fall 0 = 0 := by simpa only [rise_zero] using fall_rise 0

theorem fall_pos {x : ℝ} (hx : 0 < x) : 0 < fall x := by
  simpa only [fall_zero] using fall.strictMono hx

theorem rise_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt rise ((1+v)*Real.exp v) v := by
  have he : rise =ᶠ[𝓝 v] (fun u => u * Real.exp u) :=
    (eventually_gt_nhds hv).mono (fun _ h => rise_pos h)
  simpa only [add_mul, id_eq] using
    ((hasDerivAt_id v).mul (Real.hasDerivAt_exp v)).congr_of_eventuallyEq he

theorem fall_deriv {w : ℝ} (hw : 0 < w) :
    HasDerivAt fall (((1+fall w) * Real.exp (fall w))⁻¹) w := by
  have hv := fall_pos hw
  exact HasDerivAt.of_local_left_inverse fall.continuous.continuousAt
    (rise_deriv hv) (by positivity) (.of_forall rise_fall)

/-- This stage changes the rise coordinate by a positive constant factor. -/
def squeeze (b R d : ℝ) : Stage := ⟨-d*b, d*R, -b*b, b*(1+R)⟩

theorem squeeze_flight {b R d x y : ℝ} (hb : b ≠ 0) (hx : 0 < R-b*x)
    (hxy : rise (R-b*y) = rise (R-b*x) * Real.exp (-d)) :
    (squeeze b R d).Flight x y := by
  let a := rise (R-b*x)
  have ha : 0 < a := by simp only [a, rise_pos hx]; positivity
  let E := fun t => a * Real.exp (-d*t)
  let V := fun t => fall (E t)
  let γ := fun t => (R - V t)/b
  have he (t : ℝ) : 0 < E t := mul_pos ha (Real.exp_pos _)
  have hv (t : ℝ) : 0 < V t := fall_pos (he t)
  have eg (t : ℝ) : R - b*γ t = V t := by dsimp [γ]; field_simp; ring
  have hd (t : ℝ) : (squeeze b R d).den (γ t) = b*(1+V t) := by
    rw [← eg]; unfold Stage.den squeeze; ring
  refine ⟨γ, ?_, ?_, fun t _ => ⟨?_, ?_⟩⟩
  · have e : V 0 = R-b*x := by simp [V, E, a]
    dsimp only [γ]
    rw [e]
    field_simp
    ring
  · have e : V 1 = R-b*y := by simp [V, E, a, ← hxy]
    dsimp only [γ]
    rw [e]
    field_simp
    ring
  · rw [hd]
    exact mul_ne_zero hb (ne_of_gt (by linarith [hv t]))
  · have e : E t = V t * Real.exp (V t) := by
      rw [← rise_pos (hv t)]
      exact (rise_fall _).symm
    have de : HasDerivAt E (-d * E t) t := by
      convert (((hasDerivAt_id t).const_mul (-d)).exp.const_mul a) using 1 <;>
        simp only [E, id_eq, mul_one]
      ring
    have dv : HasDerivAt V ((((1+V t)*Real.exp (V t))⁻¹) * (-d * E t)) t :=
      (fall_deriv (he t)).comp t de
    have dg := ((dv.const_sub R).div_const b)
    have hnum : (squeeze b R d).num (γ t) = d * V t := by
      rw [← eg]; unfold Stage.num squeeze; ring
    have hv1 : 1 + V t ≠ 0 := ne_of_gt (by linarith [hv t])
    change HasDerivAt (fun t => (R - V t)/b) _ t
    rw [Stage.vel, hd, hnum]
    convert dg using 1
    rw [e]
    field_simp

end Thirteen.Word
