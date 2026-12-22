module

public import Sextic.PassageImpulse
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Smooth local solutions of a weighted integral equation on the line

The state trajectory is an element of the Banach algebra of bounded continuous
functions on ℝ. Integrating after multiplication by `weight` is a bounded
linear map into the same Banach space. The inverse function theorem near zero
perturbation solves the integral equation and gives a smooth map of both the
initial state and perturbation parameter.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

abbrev Trajectory := ℝ →ᵇ ℝ

def constant : ℝ →L[ℝ] Trajectory :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

@[simp] theorem constant_apply (a v : ℝ) : constant a v = a := by
  change a * 1 = a
  rw [mul_one]

def weighted (f : Trajectory) (v : ℝ) := f v * weight v

theorem continuous_weighted (f : Trajectory) : Continuous (weighted f) :=
  f.continuous.mul continuous_weight

theorem weighted_norm (f : Trajectory) (v : ℝ) : ‖weighted f v‖ ≤ ‖f‖ * weight v := by
  rw [weighted, norm_mul, Real.norm_of_nonneg (weight_pos v).le]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm v) (weight_pos v).le

theorem weighted_integrable (f : Trajectory) : Integrable (weighted f) :=
  (weight_integrable.const_mul ‖f‖).mono' (continuous_weighted f).aestronglyMeasurable
    (Eventually.of_forall (weighted_norm f))

def integrate (s : Set ℝ) : Trajectory →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ v in s, weighted f v
      map_add' := by
        intro f g
        have h (v : ℝ) : weighted (f + g) v = weighted f v + weighted g v := add_mul _ _ _
        simp_rw [h]
        exact integral_add (weighted_integrable f).integrableOn (weighted_integrable g).integrableOn
      map_smul' := by
        intro r f
        have h (v : ℝ) : weighted (r • f) v = r * weighted f v := mul_assoc _ _ _
        simp_rw [h]
        exact integral_const_mul _ _ }
    Real.pi (by
      intro f
      change ‖∫ v in s, weighted f v‖ ≤ _
      calc
        _ ≤ ∫ v in s, ‖f‖ * weight v :=
          norm_integral_le_of_norm_le (weight_integrable.const_mul _).integrableOn
            (Eventually.of_forall (weighted_norm f))
        _ = ‖f‖ * ∫ v in s, weight v := integral_const_mul _ _
        _ ≤ ‖f‖ * ∫ v, weight v := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral weight_integrable (Eventually.of_forall fun v => (weight_pos v).le))
          (norm_nonneg _)
        _ = _ := by rw [integral_weight, mul_comm])

theorem integrate_norm (s : Set ℝ) (f : Trajectory) : ‖integrate s f‖ ≤ Real.pi * ‖f‖ := by
  apply ((integrate s).le_opNorm f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact LinearMap.mkContinuous_norm_le _ Real.pi_pos.le _

theorem integrate_derivative (f : Trajectory) (v : ℝ) :
    HasDerivAt (fun x => integrate (Iic x) f) (weighted f v) v := by
  have hi := weighted_integrable f
  have he : (fun x => integrate (Iic x) f) =
      (fun x => integrate (Iic 0) f + ∫ y in (0 : ℝ)..x, weighted f y) := by
    funext x
    exact sub_eq_iff_eq_add'.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_weighted f).continuousAt).const_add _

def primitive : Trajectory →L[ℝ] Trajectory :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun v => integrate (Iic v) f)
        (continuous_iff_continuousAt.mpr (fun v => (integrate_derivative f v).continuousAt))
        (Real.pi * ‖f‖) (fun v => integrate_norm (Iic v) f)
      map_add' := by intro f g; ext v; exact (integrate (Iic v)).map_add f g
      map_smul' := by intro r f; ext v; exact (integrate (Iic v)).map_smul r f }
    Real.pi (fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr
      (fun v => integrate_norm (Iic v) f))

theorem primitive_atTop (f : Trajectory) :
    Tendsto (primitive f) atTop (𝓝 (integrate univ f)) := by
  change Tendsto (fun x => ∫ v in Iic x, weighted f v) _ (𝓝 (∫ v in univ, weighted f v))
  rw [setIntegral_univ]
  exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated (weighted_integrable f)

theorem primitive_atBot (f : Trajectory) : Tendsto (primitive f) atBot (𝓝 0) := by
  have hi := weighted_integrable f
  have h := (aecover_Ioi (μ := volume) (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot))
    |>.integral_tendsto_of_countably_generated hi
  have he (v : ℝ) : primitive f v = (∫ x, weighted f x) - ∫ x in Ioi v, weighted f x :=
    eq_sub_of_add_eq (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn)
  have h' := h.const_sub (∫ x, weighted f x)
  simpa only [id_eq, ← he, sub_self] using h'

/-- Near a constant trajectory and parameter zero, the perturbative fixed-point
equation has a smoothly varying local solution. -/
theorem smooth_fixed_point (A : Trajectory → Trajectory) (a : ℝ)
    (hA : ContDiffAt ℝ ⊤ A (constant a)) :
    ∃ X : ℝ × ℝ → Trajectory,
      ContDiffAt ℝ ⊤ X (a,0) ∧ X (a,0) = constant a ∧
      (∀ᶠ p in 𝓝 (a,0), X p = constant p.1 + p.2 • A (X p)) ∧
      (∀ᶠ q in 𝓝 (constant a, (0 : ℝ)), ∀ b,
        q.1 = constant b + q.2 • A q.1 → q.1 = X (b,q.2)) := by
  let x := constant a
  let R := fun p : Trajectory × ℝ => (p.1 - p.2 • (A p.1 - A x), p.2)
  let S := fun p : ℝ × ℝ => (constant p.1 + p.2 • A x, p.2)
  have hx : R (x,0) = (x,0) := by simp [R]
  have hs : S (a,0) = R (x,0) := by simp [S, hx, x]
  have hS : ContDiffAt ℝ ⊤ S (a,0) :=
    ((constant.contDiff.contDiffAt.comp _ contDiffAt_fst).add
      (contDiffAt_snd.smul contDiffAt_const)).prodMk contDiffAt_snd
  have hF : ContDiffAt ℝ ⊤ (fun p : Trajectory × ℝ => A p.1 - A x) (x,0) :=
    (hA.comp (f := Prod.fst) (x, (0 : ℝ)) contDiffAt_fst).sub contDiffAt_const
  have hR : ContDiffAt ℝ ⊤ R (x,0) :=
    (contDiffAt_fst.sub (contDiffAt_snd.smul hF)).prodMk contDiffAt_snd
  let e := ContinuousLinearEquiv.refl ℝ (Trajectory × ℝ)
  have hd : HasFDerivAt R (e : (Trajectory × ℝ) →L[ℝ] (Trajectory × ℝ)) (x,0) := by
    have h := (hF.differentiableAt (by simp)).hasFDerivAt
    have hh := (hasFDerivAt_fst.sub (hasFDerivAt_snd.smul h)).prodMk hasFDerivAt_snd
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [e]
  let g := hR.localInverse hd (by simp)
  let X := fun p => (g (S p)).1
  have hg : ContDiffAt ℝ ⊤ g (S (a,0)) := hs.symm ▸ hR.to_localInverse hd (by simp)
  have hgs : g (S (a,0)) = (x,0) := by rw [hs]; exact hR.localInverse_apply_image hd (by simp)
  have hstrict := hR.hasStrictFDerivAt' hd (by simp)
  refine ⟨X, (hg.comp _ hS).fst, congrArg Prod.fst hgs, ?_, ?_⟩
  · have hright : ∀ᶠ q in 𝓝 (S (a,0)), R (g q) = q := hs.symm ▸ hstrict.eventually_right_inverse
    filter_upwards [hS.continuousAt.eventually hright] with p hp
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    change (g (S p)).2 = p.2 at h₂
    change X p - (g (S p)).2 • (A (X p) - A x) = constant p.1 + p.2 • A x at h₁
    rw [h₂, smul_sub, sub_eq_iff_eq_add] at h₁
    simpa [add_assoc, add_sub_cancel_left] using h₁
  · filter_upwards [hstrict.eventually_left_inverse] with q hq b hb
    change g (R q) = q at hq
    have he : R q = S (b,q.2) := by
      apply Prod.ext
      · change q.1 - q.2 • (A q.1 - A x) = constant b + q.2 • A x
        rw [smul_sub, sub_eq_iff_eq_add]
        simpa [add_assoc] using hb
      · rfl
    rw [he] at hq
    exact (congrArg Prod.fst hq).symm

/-- A local passage through the whole real line. The time variable increases
from minus to plus infinity. Reversed travel is encoded in the field. -/
structure FlowPatch (F : ℝ → ℝ → ℝ) (a : ℝ) where
  state : ℝ × ℝ → Trajectory
  exitPoint : ℝ × ℝ → ℝ
  state_smooth : ContDiffAt ℝ ⊤ state (a,0)
  exit_smooth : ContDiffAt ℝ ⊤ exitPoint (a,0)
  solves : ∀ᶠ p in 𝓝 (a,0),
    Tendsto (state p) atBot (𝓝 p.1) ∧ Tendsto (state p) atTop (𝓝 (exitPoint p)) ∧
    ∀ v, HasDerivAt (state p) (p.2 * F v (state p v)) v
  unique_local : ∀ᶠ q : Trajectory × ℝ in 𝓝 (constant a, 0), ∀ b : ℝ,
    Tendsto q.1 atBot (𝓝 b) → (∀ v, HasDerivAt q.1 (q.2 * F v (q.1 v)) v) →
    q.1 = state (b,q.2)
  zero_variation : ∀ᶠ b in 𝓝 a,
    state (b,0) = constant b ∧ exitPoint (b,0) = b ∧
    HasDerivAt (fun ε => exitPoint (b,ε)) (∫ v, F v b) 0

/-- A smooth trajectory-space lift of the field divided by `weight` suffices. -/
theorem exists_flowPatch {F : ℝ → ℝ → ℝ} {a : ℝ} {G : Trajectory → Trajectory}
    (hG : ContDiffAt ℝ ⊤ G (constant a))
    (he : ∀ᶠ f in 𝓝 (constant a), ∀ v, weighted (G f) v = F v (f v)) :
    Nonempty (FlowPatch F a) := by
  obtain ⟨X, hX, hX₀, hfix, huniq⟩ :=
    smooth_fixed_point (primitive ∘ G) a (primitive.contDiff.contDiffAt.comp _ hG)
  let Y := G ∘ X
  let H := (integrate univ) ∘ Y
  let E := fun p : ℝ × ℝ => p.1 + p.2 * H p
  have hY : ContDiffAt ℝ ⊤ Y (a,0) := (hX₀.symm ▸ hG).comp _ hX
  have hH : ContDiffAt ℝ ⊤ H (a,0) := (integrate univ).contDiff.contDiffAt.comp _ hY
  have hE : ContDiffAt ℝ ⊤ E (a,0) := contDiffAt_fst.add (contDiffAt_snd.mul hH)
  have heX : ∀ᶠ p in 𝓝 (a,0), ∀ v, weighted (Y p) v = F v (X p v) :=
    hX.continuousAt.eventually (hX₀.symm ▸ he)
  refine ⟨⟨X, E, hX, hE, ?_, ?_, ?_⟩⟩
  · filter_upwards [hfix, heX] with p hp hv
    have hx : (⇑(X p) : ℝ → ℝ) = fun v => p.1 + p.2 * primitive (Y p) v := by
      funext v
      have h := congrArg (fun f : Trajectory => f v) hp
      change X p v = constant p.1 v + p.2 * primitive (Y p) v at h
      simpa using h
    constructor
    · rw [hx]
      simpa using ((primitive_atBot (Y p)).const_mul p.2).const_add p.1
    constructor
    · rw [hx]
      exact ((primitive_atTop (Y p)).const_mul p.2).const_add p.1
    · intro v
      rw [← hv, hx]
      exact ((integrate_derivative (Y p) v).const_mul p.2).const_add p.1
  · have he' : ∀ᶠ q in 𝓝 (constant a, (0 : ℝ)), ∀ v, weighted (G q.1) v = F v (q.1 v) :=
      (continuousAt_fst : ContinuousAt Prod.fst (constant a, (0 : ℝ))).eventually he
    filter_upwards [huniq, he'] with q hq hv b hb hd
    apply hq b
    ext v
    change q.1 v = constant b v + q.2 * ∫ x in Iic v, weighted (G q.1) x
    rw [constant_apply, ← integral_const_mul]
    have h (x : ℝ) : HasDerivAt q.1 (q.2 * weighted (G q.1) x) x := by rw [hv]; exact hd x
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => h x)
      ((weighted_integrable (G q.1)).const_mul q.2).integrableOn hb]
    ring
  · have hb : ContinuousAt (fun b : ℝ => (b, (0 : ℝ))) a :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hb.eventually hfix, hb.eventually heX,
      hb.eventually (hH.eventually (by simp))] with b hb₀ hbe hbd
    have hx : X (b,0) = constant b := by simpa using hb₀
    refine ⟨hx, by simp [E], ?_⟩
    have hd : DifferentiableAt ℝ (fun ε : ℝ => H (b,ε)) 0 :=
      (hbd.differentiableAt (by simp)).comp (f := fun ε : ℝ => (b,ε)) 0
        ((differentiableAt_const b).prodMk differentiableAt_id)
    have hh := ((hasDerivAt_id' (0 : ℝ)).mul hd.hasDerivAt).const_add b
    have hi : H (b,0) = ∫ v, F v b := by
      change (∫ v in univ, weighted (Y (b,0)) v) = _
      rw [setIntegral_univ]
      simp_rw [hbe, hx, constant_apply]
    simpa only [one_mul, zero_mul, add_zero, hi] using! hh

end Sextic.Passage
