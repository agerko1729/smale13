module

public import Thirteen.Plane.Exact
public import Thirteen.Plane.Lift

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open MvPolynomial Forcing
variable {L : ℕ} (F : Forcing L)

/-- Constant positive scalar drift in the squared-radius label. -/
def perturbed (b p : ℝ) : Hilbert16.Field :=
  fun j => F.field b j - C p * F.denom b * X j

/-- Time rescaling strictly positive on the annulus traversed by the full family. -/
def pad (b : ℝ) (n : ℕ) : PP := (X 0 + C (2+2*b))^n

def padded (b p : ℝ) (n : ℕ) : Hilbert16.Field := fun j => pad b n * perturbed F b p j

theorem degree_perturbed (b p : ℝ) (j : Fin 2) :
    (perturbed F b p j).totalDegree = 6*L+3 := by
  have hd := F.exact_field b j
  have hl : (-(C p * F.denom b * X j)).totalDegree < (F.field b j).totalDegree := by
    rw [totalDegree_neg,hd]
    have h := totalDegree_mul (C p * F.denom b) (X j)
    have h' := totalDegree_mul (C p) (F.denom b)
    rw [totalDegree_X] at h
    rw [totalDegree_C,(F.exact_denom b).1] at h'
    omega
  rw [perturbed,sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt hl,hd]

private theorem degree_pad (a : ℝ) (n : ℕ) :
    ((X 0 + C a : Forcing.PP)^n).totalDegree = n ∧ (X 0 + C a : Forcing.PP)^n ≠ 0 := by
  let q := (X 0 + C a : Forcing.PP)
  have hd : q.totalDegree = 1 := by
    rw [show q = X 0 + C a from rfl, totalDegree_add_eq_left_of_totalDegree_lt (by simp),
      totalDegree_X]
  have hn : q ≠ 0 := by intro h; simp [h] at hd
  change (q^n).totalDegree = n ∧ q^n ≠ 0
  refine ⟨?_,pow_ne_zero _ hn⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hn) hn, ih, hd]

theorem degree_padded (b p : ℝ) (n : ℕ) (j : Fin 2) :
    (padded F b p n j).totalDegree = n + (6*L+3) := by
  have h := degree_perturbed F b p j
  have hn : perturbed F b p j ≠ 0 := by intro he; rw [he,totalDegree_zero] at h; omega
  obtain ⟨hd,he⟩ := degree_pad (2+2*b) n
  rw [padded,pad,totalDegree_mul_of_isDomain he hn,hd,h]

theorem pad_pos (b : ℝ) (n : ℕ) (s θ : ℝ) (hs : |s| < b) :
    0 < eval (polar (Real.sqrt (b-s)) θ) (pad b n) := by
  have h := abs_lt.mp hs
  have hb : 0 < b := (abs_nonneg s).trans_lt hs
  have hr := Real.sqrt_nonneg (b-s)
  have hr' := Real.sq_sqrt (sub_nonneg.mpr h.2.le)
  have he := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) hr
  rw [pad,map_pow,map_add,eval_C,eval_X]
  apply pow_pos
  change 0 < Real.sqrt (b-s) * Real.sin θ + (2+2*b)
  nlinarith [sq_nonneg (Real.sqrt (b-s)-1)]

theorem velocity_perturbed (b p : ℝ) (z : Plane) (j : Fin 2) :
    velocity (perturbed F b p) z j = velocity (F.field b) z j - p * eval z (F.denom b) * z j := by
  simp [perturbed,velocity]

theorem velocity_padded (b p : ℝ) (n : ℕ) (z : Plane) :
    velocity (padded F b p n) z = eval z (pad b n) • velocity (perturbed F b p) z := by
  funext j
  simp [padded,velocity]

theorem padded_transverse (b p : ℝ) (n : ℕ) (s : ℝ) (hs : |s| < b) :
    velocity (padded F b p n) (point (label b s)) 0 ≠ 0 := by
  have hp := pad_pos b n s 0 hs
  rw [polar_zero] at hp
  rw [velocity_padded, Pi.smul_apply, smul_eq_mul, velocity_perturbed]
  rw [show point (label b s) 0 = 0 from rfl,mul_zero,sub_zero]
  exact mul_ne_zero hp.ne' (F.field_transverse b s (abs_lt.mp hs).2)

theorem perturbed_deriv {b p t : ℝ} {u : ℝ → ℝ} (hb : u t < b)
    (hu : HasDerivAt u (F.speed t (u t) + p) t) :
    HasDerivAt (F.lifted b u)
      ((eval (F.lifted b u t) (F.clockP b))⁻¹ • velocity (perturbed F b p) (F.lifted b u t)) t := by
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
  have hdr : HasDerivAt (fun x => Real.sqrt (b-u x)) (-(F.speed t (u t) + p)/(2*r)) t := by
    simpa only [zero_sub] using ((hasDerivAt_const t b).fun_sub hu).sqrt (sub_pos.mpr hb).ne'
  have hdθ : HasDerivAt (fun x => F.omega*x) F.omega t := by
    simpa using (hasDerivAt_id' t).const_mul F.omega
  change HasDerivAt (F.lifted b u) ((eval z (F.clockP b))⁻¹ • velocity (perturbed F b p) z) t
  have hz₀ : z 0 = r * Real.sin (F.omega*t) := rfl
  have hz₁ : z 1 = -(r * Real.cos (F.omega*t)) := rfl
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · refine (hdr.fun_mul hdθ.sin).congr_deriv ?_
    change _ = _ * velocity (perturbed F b p) z 0
    rw [velocity_perturbed, field_0,hc,hn,hz₀,hz₁]
    change -_/(2*r) * _ + r * _ = _
    change _ = _ * (_ - p * D * _)
    field_simp
    ring
  · refine (hdr.fun_mul hdθ.cos).fun_neg.congr_deriv ?_
    change _ = _ * velocity (perturbed F b p) z 1
    rw [velocity_perturbed, field_1,hc,hn,hz₀,hz₁]
    change -(-_/(2*r) * _ + r * _) = _
    change _ = _ * (_ - p * D * _)
    field_simp
    ring


end Thirteen.Robust
