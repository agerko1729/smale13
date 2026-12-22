module

public import Thirteen.Basic
public import Thirteen.Plane.Polynomials
public import Sextic.DegreeFiniteTime
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

/-- Clearing a positive clock. Adapted from Sextic.DegreeFiniteTime. -/
theorem clock_hit {V : Hilbert16.Field} {T x y : ℝ} {c : ℝ → ℝ} {z : ℝ → Plane}
    (hx : x < 0) (hy : y < 0) (hT : 0 < T)
    (htx : velocity V (point x) 0 ≠ 0) (hty : velocity V (point y) 0 ≠ 0)
    (h₀ : z 0 = point x) (h₁ : z T = point y)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt z ((c t)⁻¹ • velocity V (z t)) t)
    (hh : ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ 0 < z t 1) :
    ∃ t f, StrictHit V 0 x y t f := by
  obtain ⟨e,he₀,hpT,hd'⟩ := finite_clock hT
    (hc.inv₀ fun t ht => (hp t ht).ne') (fun t ht => inv_pos.mpr (hp t ht))
  have he : e.symm 0 = 0 := by simpa [he₀] using e.symm_apply_apply 0
  have hclear (t : ℝ) (ht : t ∈ Ioo 0 (e T)) :
      (z ∘ e.symm) t 0 ≠ 0 ∨ 0 < (z ∘ e.symm) t 1 :=
    hh _ ⟨by simpa [he] using e.symm.strictMono ht.1, by simpa using e.symm.strictMono ht.2⟩
  refine ⟨e T,z ∘ e.symm,⟨hx,hy,htx,hpT,
    by simpa [he] using h₀,by simpa using h₁,?_,?_⟩,hty,hclear⟩
  · intro t ht
    have ht' : e.symm t ∈ Icc 0 T := ⟨by simpa [he] using e.symm.monotone ht.1,
      by simpa using e.symm.monotone ht.2⟩
    have he' : HasDerivAt e.symm (c (e.symm t)) t := by simpa using hd' _ ht'
    simpa only [smul_smul, mul_inv_cancel₀ (hp _ ht').ne', one_smul, Function.comp_apply]
      using (hd _ ht').scomp t he'
  · intro t ht v hv' heq
    rcases hclear t ht with hx'|hy'
    · exact hx' (congrFun heq 0)
    · rw [heq] at hy'
      exact (not_lt_of_ge hv'.le) hy'

namespace Forcing
open MvPolynomial
variable {L : ℕ} (F : Forcing L)

def label (b s : ℝ) : ℝ := -Real.sqrt (b-s)

def lifted (b : ℝ) (u : ℝ → ℝ) (t : ℝ) : Plane :=
  polar (Real.sqrt (b-u t)) (F.omega*t)

@[simp] theorem polar_zero (r : ℝ) : polar r 0 = point (-r) := by simp [polar, point]
@[simp] theorem polar_turn (r : ℝ) : polar r (2*Real.pi) = point (-r) := by
  simp [polar, point]

theorem polar_clear {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (2*Real.pi)) :
    polar r θ 0 ≠ 0 ∨ 0 < polar r θ 1 := by
  rcases lt_trichotomy θ Real.pi with h | rfl | h
  · left
    exact mul_ne_zero hr.ne' (Real.sin_pos_of_pos_of_lt_pi hθ.1 h).ne'
  · right
    simpa [polar] using hr
  · left
    have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ-2*Real.pi) (by linarith [hθ.2])
      (by linarith)
    rw [Real.sin_sub_two_pi] at hs
    exact mul_ne_zero hr.ne' hs.ne

theorem field_0 (b : ℝ) (z : Plane) :
    velocity (F.field b) z 0 =
      -(F.omega * eval z (F.clockP b) * z 1) - eval z (F.numer b) * z 0 := by
  simp [velocity, field, spin]

theorem field_1 (b : ℝ) (z : Plane) :
    velocity (F.field b) z 1 =
      F.omega * eval z (F.clockP b) * z 0 - eval z (F.numer b) * z 1 := by
  simp [velocity, field, spin]

theorem field_transverse (b s : ℝ) (hs : s < b) :
    velocity (F.field b) (point (label b s)) 0 ≠ 0 := by
  have h : 0 < Real.sqrt (b-s) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hp := F.polar_clock_pos b _ 0 h
  rw [polar_zero] at hp
  rw [field_0]
  change -(F.omega * eval (point (-Real.sqrt (b-s))) (F.clockP b) * (-Real.sqrt (b-s))) -
    _ * 0 ≠ 0
  simp only [mul_zero, sub_zero, mul_neg, neg_neg]
  exact (mul_pos (mul_pos F.omega_pos hp) h).ne'

theorem lifted_deriv {b t : ℝ} {u : ℝ → ℝ} (hb : u t < b)
    (hu : HasDerivAt u (F.speed t (u t)) t) :
    HasDerivAt (F.lifted b u)
      ((eval (F.lifted b u t) (F.clockP b))⁻¹ • velocity (F.field b) (F.lifted b u t)) t := by
  let r := Real.sqrt (b-u t)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have he : b-r^2 = u t := by rw [Real.sq_sqrt (sub_nonneg.mpr hb.le)]; ring
  let z := F.lifted b u t
  let D := eval z (F.denom b)
  have hD : 0 < D := F.polar_denom_pos b r (F.omega*t) hr
  have hc : eval z (F.clockP b) = 2*r^2*D := by
    dsimp only [z, clockP, lifted]
    rw [map_mul, map_mul, eval_C, polar_Q]
    rfl
  have hn : eval z (F.numer b) = F.speed t (u t)*D := by
    rw [← he]
    exact F.polar_numer b r t
  have hdr : HasDerivAt (fun x => Real.sqrt (b-u x)) (-F.speed t (u t)/(2*r)) t := by
    simpa only [zero_sub] using ((hasDerivAt_const t b).fun_sub hu).sqrt (sub_pos.mpr hb).ne'
  have hdθ : HasDerivAt (fun x => F.omega*x) F.omega t := by
    simpa using (hasDerivAt_id' t).const_mul F.omega
  change HasDerivAt (F.lifted b u) ((eval z (F.clockP b))⁻¹ • velocity (F.field b) z) t
  have hz₀ : z 0 = r * Real.sin (F.omega*t) := rfl
  have hz₁ : z 1 = -(r * Real.cos (F.omega*t)) := rfl
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · refine (hdr.fun_mul hdθ.sin).congr_deriv ?_
    change _ = _ * velocity (F.field b) z 0
    rw [field_0,hc,hn,hz₀,hz₁]
    change -_/(2*r) * _ + r * _ = _
    field_simp
    ring
  · refine (hdr.fun_mul hdθ.cos).fun_neg.congr_deriv ?_
    change _ = _ * velocity (F.field b) z 1
    rw [field_1,hc,hn,hz₀,hz₁]
    change -(-_/(2*r) * _ + r * _) = _
    field_simp
    ring

theorem lifted_hit {b T : ℝ} (hT : 0 < T) (he : F.omega*T = 2*Real.pi)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Icc 0 T, u t < b ∧ HasDerivAt u (F.speed t (u t)) t) :
    ∃ t f, StrictHit (F.field b) 0 (label b (u 0)) (label b (u T)) t f := by
  let z := F.lifted b u
  let c := fun t => eval (z t) (F.clockP b)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Real.sqrt (b-u t) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (hu t ht).1)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt z ((c t)⁻¹ • velocity (F.field b) (z t)) t :=
    F.lifted_deriv (hu t ht).1 (hu t ht).2
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have h₀ : 0 ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h₁ : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  refine clock_hit (neg_neg_of_pos (hp 0 h₀)) (neg_neg_of_pos (hp T h₁)) hT
    (F.field_transverse b _ (hu _ h₀).1) (F.field_transverse b _ (hu _ h₁).1)
    (by simp [z, lifted, label]) (by simp [z, lifted, he, label])
    ((F.clockP b).continuous_eval.comp_continuousOn hz)
    (fun t ht => F.polar_clock_pos b _ _ (hp t ht)) hd ?_
  intro t ht
  exact polar_clear (hp t ⟨ht.1.le,ht.2.le⟩) ⟨mul_pos F.omega_pos ht.1,
    he ▸ mul_lt_mul_of_pos_left ht.2 F.omega_pos⟩

end Forcing
end Thirteen
