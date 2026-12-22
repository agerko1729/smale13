module

public import Sextic.DegreeFlowCurves
public import Sextic.DegreeFlowImplicit
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/LocalFlow/Family.lean. -/

/-!
# Analytic flow for parameters in a Banach space

Solve an integral equation on the Banach space of continuous curves
on `[-1, 1]`, using time as a parameter. Local uniqueness identifies
curves for shorter times with rescalings of a curve for a fixed positive
time. Endpoint evaluation solves the ODE for both signs of time.
-/

noncomputable section
namespace Hilbert16.LocalFlow

open Set Filter Topology

/-- The initial point and the field are determined by the parameters.
Substitution of the field into continuous curves must be analytic. -/
structure Family (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  start : B →L[ℝ] Plane
  v : B → Plane → Plane
  speed : B → Curve → Curve
  speed_apply : ∀ b q s, speed b q s = v b (q s)
  analytic_speed : ∀ z : (B × ℝ) × Curve, AnalyticAt ℝ (fun w => speed w.1.1 w.2) z

namespace Family

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem rescale_speed (c : ℝ) (V : Family B) (b : B) (q : Curve) :
    rescale c (V.speed b q) = V.speed b (rescale c q) := by
  apply ContinuousMap.ext
  intro s
  rw [V.speed_apply]
  exact V.speed_apply b q (clamp (c * (s : ℝ)))

private def Equation (V : Family B) (b : B) (t : ℝ) (q : Curve) : Prop :=
  q = constant (V.start b) + t • volterra (V.speed b q)

private theorem Equation.rescaled {V : Family B} {b : B} {t : ℝ} {q : Curve}
    (hq : Equation V b t q) {c : ℝ} (hc : |c| ≤ 1) :
    Equation V b (c * t) (rescale c q) := by
  unfold Equation
  calc
    rescale c q = rescale c (constant (V.start b) + t • volterra (V.speed b q)) :=
      congrArg (rescale c) hq
    _ = constant (V.start b) + t • rescale c (volterra (V.speed b q)) := rfl
    _ = constant (V.start b) + (c * t) • volterra (V.speed b (rescale c q)) := by
      rw [rescale_volterra _ hc, rescale_speed, smul_smul, mul_comm]

private theorem Equation.derivative {V : Family B} {b : B} {t : ℝ} {q : Curve}
    (hq : Equation V b t q) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (extend q) (t • V.v b (extend q s)) s := by
  have hnear : extend q =ᶠ[𝓝 s] (fun r => V.start b + t • primitive (V.speed b q) r) := by
    filter_upwards [Icc_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2] with r hr
    calc
      extend q r = V.start b + t • extend (volterra (V.speed b q)) r :=
        congrArg (fun u => extend u r) hq
      _ = V.start b + t • primitive (V.speed b q) r := by rw [extend_volterra hr]
  have hd := ((primitive_hasDerivAt (V.speed b q) s).const_smul t).const_add (V.start b)
  have he : extend (V.speed b q) s = V.v b (extend q s) :=
    V.speed_apply b q (clamp s)
  rw [he] at hd
  exact hd.congr_of_eventuallyEq hnear

variable [CompleteSpace B]

private theorem solve (V : Family B) (b₀ : B) :
    ∃ Q : B × ℝ → Curve, AnalyticAt ℝ Q (b₀, 0) ∧ Q (b₀, 0) = constant (V.start b₀) ∧
      (∀ᶠ a in 𝓝 ((b₀, 0) : B × ℝ), Equation V a.1 a.2 (Q a)) ∧
      ∀ᶠ z in 𝓝 (((b₀, 0), constant (V.start b₀)) : (B × ℝ) × Curve),
        Equation V z.1.1 z.1.2 z.2 → z.2 = Q z.1 := by
  exact analytic_fixed_point (t := Prod.snd) (u := fun a : B × ℝ => constant (V.start a.1))
    (H := fun z => volterra (V.speed z.1.1 z.2)) analyticAt_snd rfl
    ((constant.analyticAt _).comp ((V.start.analyticAt _).comp analyticAt_fst))
    ((volterra.analyticAt _).comp (V.analytic_speed _))

private def endpoint : I := ⟨1, by norm_num [I]⟩

theorem construct (V : Family B) (b₀ : B) :
    ∃ F : B × ℝ → Plane, AnalyticAt ℝ F (b₀, 0) ∧
      (∀ᶠ b in 𝓝 b₀, F (b, 0) = V.start b) ∧
      ∀ᶠ a in 𝓝 ((b₀, 0) : B × ℝ),
        HasDerivAt (fun t => F (a.1, t)) (V.v a.1 (F a)) a.2 := by
  let a₀ : B × ℝ := (b₀, 0)
  obtain ⟨Q, hQ, hcenter, hsol, huniq⟩ := solve V b₀
  let F := fun a => Q a endpoint
  let ev : Curve →L[ℝ] Plane := ContinuousMap.evalCLM ℝ endpoint
  have hF : AnalyticAt ℝ F a₀ := (ev.analyticAt _).comp hQ
  refine ⟨F, hF, ?_, ?_⟩
  · have h₀ : Tendsto (fun b : B => (b, (0 : ℝ))) (𝓝 b₀) (𝓝 a₀) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [h₀.eventually hsol] with b hb
    have heq : Q (b, 0) = constant (V.start b) := by simpa [Equation] using hb
    exact congrArg (fun q : Curve => q endpoint) heq
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.mp huniq
  have hsmall : ∀ᶠ a in 𝓝 a₀, dist (Q a) (constant (V.start b₀)) < ε := by
    rw [← hcenter]
    exact hQ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp (hsol.and hsmall)
  obtain ⟨T, hT, hTsmall⟩ := exists_between (lt_min hε hδ)
  have hTε := hTsmall.trans_le (min_le_left ε δ)
  have hTδ := hTsmall.trans_le (min_le_right ε δ)
  refine Metric.eventually_nhds_iff.mpr ⟨T, hT, ?_⟩
  rintro ⟨b, t⟩ hbt
  have hb : dist b b₀ < T := (max_lt_iff.mp hbt).1
  have ht : |t| < T := by simpa using (max_lt_iff.mp hbt).2
  let q := Q (b, T)
  have ham : dist (b, T) a₀ < δ :=
    max_lt (hb.trans hTδ) (by simpa [a₀, abs_of_pos hT] using hTδ)
  obtain ⟨hq, hqε⟩ := he ham
  have hratio {s : ℝ} (hs : |s| < T) : |s / T| < 1 := by
    rw [abs_div, abs_of_pos hT]
    exact (div_lt_one hT).mpr hs
  have hform {s : ℝ} (hs : |s| < T) : F (b, s) = extend q (s / T) := by
    have hr : Equation V b s (rescale (s / T) q) := by
      have h := hq.rescaled (hratio hs).le
      simpa only [div_mul_cancel₀ _ hT.ne'] using h
    have hdist : dist ((b, s), rescale (s / T) q) (a₀, constant (V.start b₀)) < ε :=
      max_lt (max_lt (hb.trans hTε) (by simpa [a₀] using hs.trans hTε))
        ((dist_rescale_constant _ q (V.start b₀)).trans_lt hqε)
    have heq : rescale (s / T) q = Q (b, s) := hu hdist hr
    change Q (b, s) endpoint = _
    rw [← heq]
    exact congrArg (extend q) (mul_one _)
  have hd := (hq.derivative (hratio ht)).scomp t ((hasDerivAt_id' t).div_const T)
  have hd' : HasDerivAt (fun s => extend q (s / T)) (V.v b (F (b, t))) t := by
    rw [hform ht]
    simpa only [Function.comp_def, smul_smul, div_mul_cancel₀ _ hT.ne', one_smul] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with s hs
  exact hform (abs_lt.mpr hs)

end Family
end Hilbert16.LocalFlow
