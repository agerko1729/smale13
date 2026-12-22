module

public import Thirteen.Tuning.Chord
public import Thirteen.Tuning.Depend
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

abbrev Knobs := ℝ × ℝ
abbrev Param := ℝ × Knobs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_partial {u : X → ℝ → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n+1) (Function.uncurry u)) :
    ContDiff ℝ n (Function.uncurry fun x => deriv (u x)) := by
  have hc : ContDiff ℝ n (fderiv ℝ (Function.uncurry u)) := hu.fderiv_right le_rfl
  have he : (Function.uncurry fun x => deriv (u x)) =
      (fun z => fderiv ℝ (Function.uncurry u) z (0,1)) := by
    funext z
    obtain ⟨x,t⟩ := z
    have hd := (hu.differentiable (by positivity) (x,t)).hasFDerivAt
    have h : HasDerivAt (fun t : ℝ => (x,t)) (0,1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hd.comp_hasDerivAt _ h).deriv
  rw [he]
  exact hc.clm_apply contDiff_const

/-- A normalized profile with its regularity including dependence on all three parameters. -/
structure Family where
  p : Param → ℝ → ℝ
  smooth : ContDiff ℝ 2 (Function.uncurry p)

namespace Family
variable (f : Family)
def v (q : Param) := deriv (f.p q)
def w (q : Param) := deriv (f.v q)

theorem smooth_v : ContDiff ℝ 1 (Function.uncurry f.v) :=
  smooth_partial (n := 1) (by convert f.smooth using 1; norm_num)
theorem smooth_w : Continuous (Function.uncurry f.w) :=
  (smooth_partial (n := 0) (by convert f.smooth_v using 1; norm_num)).continuous

theorem pc (q : Param) : ContDiff ℝ 2 (f.p q) :=
  f.smooth.comp (contDiff_const.prodMk contDiff_id)
theorem vc (q : Param) : ContDiff ℝ 1 (f.v q) :=
  f.smooth_v.comp (contDiff_const.prodMk contDiff_id)
theorem wc (q : Param) : Continuous (f.w q) :=
  f.smooth_w.comp (continuous_const.prodMk continuous_id)

theorem pd (q : Param) (t : ℝ) : HasDerivAt (f.p q) (f.v q t) t :=
  ((f.pc q).differentiable (by norm_num) t).hasDerivAt
theorem vd (q : Param) (t : ℝ) : HasDerivAt (f.v q) (f.w q t) t :=
  ((f.vc q).differentiable (by norm_num) t).hasDerivAt

end Family

/-- Unscaled ordinates are multiplied by this height scale. -/
def rho (m : ℕ) (h : ℝ) := h^(2*m+4)
/-- Loss of angular sensitivity between nearby peaks. -/
def slow (m : ℕ) (h : ℝ) := h^(2*m+3)
/-- The multiplier of the restoring force in normalized coordinates. -/
def mass (m : ℕ) (h : ℝ) := rho m h * slow m h

theorem rho_slow (m : ℕ) (h : ℝ) : rho m h = h * slow m h := by
  simp [rho,slow,pow_succ,mul_comm]
theorem mass_pow (m : ℕ) (h : ℝ) : mass m h = h^(4*m+7) := by
  simp [mass,rho,slow,←pow_add,show 2*m+4+(2*m+3)=4*m+7 by omega]
theorem rho_pos (m : ℕ) {h : ℝ} (hh : 0 < h) : 0 < rho m h := pow_pos hh _
theorem slow_pos (m : ℕ) {h : ℝ} (hh : 0 < h) : 0 < slow m h := pow_pos hh _
theorem mass_pos (m : ℕ) {h : ℝ} (hh : 0 < h) : 0 < mass m h :=
  mul_pos (rho_pos m hh) (slow_pos m hh)

variable {I : Type*} {l : Filter I} {u : I → ℝ}

theorem rho_lim (m : ℕ) (h : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => rho m (u i)) l (𝓝 0) := by
  simpa [rho] using h.pow (2*m+4)
theorem slow_lim (m : ℕ) (h : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => slow m (u i)) l (𝓝 0) := by
  simpa [slow] using h.pow (2*m+3)
theorem mass_lim (m : ℕ) (h : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => mass m (u i)) l (𝓝 0) := by
  simpa [mass] using (rho_lim m h).mul (slow_lim m h)
theorem log_lim (m : ℕ) (h : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => slow m (u i) * Real.log (mass m (u i))) l (𝓝 0) := by
  have hu : Tendsto (fun i => u i * Real.log (u i)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp h
  have H := ((h.pow (2*m+2)).mul hu).const_mul (↑(4*m+7) : ℝ)
  simp only [mul_zero] at H
  apply H.congr
  intro i
  rw [mass_pow,Real.log_pow,slow,show 2*m+3=(2*m+2)+1 by omega,pow_succ]
  ring

end Thirteen.Classic.Tuning
