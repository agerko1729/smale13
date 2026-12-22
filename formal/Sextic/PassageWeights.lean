module

public import Sextic.PassageFlow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Volterra operators continuous in a strip parameter

A family of time weights is allowed to have moving discontinuities. It
must be continuous in the L¹ norm and uniformly bounded in that norm.
Multiplication by a bounded, jointly continuous function preserves
this property. Both the primitive from minus infinity and the full
integral are bounded linear operators on joint trajectories.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]

abbrev Joint (D : Type*) [TopologicalSpace D] := (D × ℝ) →ᵇ ℝ

structure Weights (D : Type*) [TopologicalSpace D] where
  k : D → ℝ → ℝ
  integrable : ∀ d, Integrable (k d)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  mass_le : ∀ d, (∫ v, ‖k d v‖) ≤ bound
  varies : ∀ d, Tendsto (fun e => ∫ v, ‖k e v - k d v‖) (𝓝 d) (𝓝 0)

namespace Weights

variable (w : Weights D)

omit [FirstCountableTopology D] in
theorem value_norm (d : D) (s : Set ℝ) : ‖∫ v in s, w.k d v‖ ≤ w.bound :=
  (norm_integral_le_integral_norm _).trans ((setIntegral_le_integral
    (w.integrable d).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans (w.mass_le d))

omit [FirstCountableTopology D] in
theorem delta_norm (e d : D) (s : Set ℝ) :
    ‖(∫ v in s, w.k e v) - ∫ v in s, w.k d v‖ ≤ ∫ v, ‖w.k e v - w.k d v‖ := by
  rw [← integral_sub (w.integrable e).integrableOn (w.integrable d).integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_le_integral ((w.integrable e).sub (w.integrable d)).norm
    (Eventually.of_forall fun _ => norm_nonneg _)

omit [FirstCountableTopology D] in
theorem total_continuous : Continuous (fun d => ∫ v in univ, w.k d v) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  apply tendsto_sub_nhds_zero_iff.mp
  exact squeeze_zero_norm (fun e => w.delta_norm e d univ) (w.varies d)

omit [FirstCountableTopology D] in
theorem partial_continuous : Continuous (fun p : D × ℝ => ∫ v in Iic p.2, w.k p.1 v) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous (fun x : ℝ => ∫ v in Iic x, w.k p.1 v) := by
    have hi := w.integrable p.1
    have he (x : ℝ) : (∫ v in Iic x, w.k p.1 v) =
        (∫ v in Iic 0, w.k p.1 v) + ∫ v in (0 : ℝ)..x, w.k p.1 v :=
      sub_eq_iff_eq_add'.mp (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
    rw [funext he]
    exact continuous_const.add (hi.continuous_primitive 0)
  have hv : Tendsto (fun q : D × ℝ => ∫ v, ‖w.k q.1 v - w.k p.1 v‖) (𝓝 p) (𝓝 0) :=
    (w.varies p.1).comp continuousAt_fst
  have h := squeeze_zero_norm (fun q : D × ℝ => w.delta_norm q.1 p.1 (Iic q.2)) hv
  have h' := h.add ((hc.comp continuous_snd).tendsto p)
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using! h'

omit [FirstCountableTopology D] in
private theorem product_integrable (f : Joint D) {g : ℝ → ℝ} (hg : Integrable g) (d : D) :
    Integrable (fun v => f (d,v) * g v) := by
  have h : Continuous (fun v : ℝ => f (d,v)) :=
    f.continuous.comp (continuous_const.prodMk continuous_id)
  apply (hg.norm.const_mul ‖f‖).mono' (h.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply Eventually.of_forall
  intro v
  change ‖f (d,v) * g v‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

omit [FirstCountableTopology D] in
private theorem product_norm (f : Joint D) {g : ℝ → ℝ} (hg : Integrable g) (d : D) :
    (∫ v, ‖f (d,v) * g v‖) ≤ ‖f‖ * ∫ v, ‖g v‖ := by
  rw [← integral_const_mul]
  apply integral_mono (product_integrable f hg d).norm (hg.norm.const_mul _)
  intro v
  change ‖f (d,v) * g v‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem fixed_weight_limit (f : Joint D) (d : D) :
    Tendsto (fun e => ∫ v, ‖f (e,v) * w.k d v - f (d,v) * w.k d v‖) (𝓝 d) (𝓝 0) := by
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => (‖f‖ + ‖f‖) * ‖w.k d v‖)
    ?_ ?_ ((w.integrable d).norm.const_mul _) ?_
  · exact Eventually.of_forall fun e => ((product_integrable f (w.integrable d) e).sub
      (product_integrable f (w.integrable d) d)).norm.aestronglyMeasurable
  · refine Eventually.of_forall fun e => Eventually.of_forall fun v => ?_
    rw [norm_norm, ← sub_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  · refine Eventually.of_forall fun v => ?_
    have h : Continuous (fun e => f (e,v) * w.k d v) :=
      (f.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    simpa only [sub_self, norm_zero] using ((h.tendsto d).sub_const (f (d,v) * w.k d v)).norm

def product (f : Joint D) : Weights D where
  k d v := f (d,v) * w.k d v
  integrable d := by exact product_integrable f (w.integrable d) d
  bound := w.bound * ‖f‖
  bound_nonneg := mul_nonneg w.bound_nonneg (norm_nonneg _)
  mass_le d := by
    rw [mul_comm]
    exact (product_norm f (w.integrable d) d).trans
      (mul_le_mul_of_nonneg_left (w.mass_le d) (norm_nonneg _))
  varies d := by
    have h := ((w.varies d).const_mul ‖f‖).add (w.fixed_weight_limit f d)
    rw [mul_zero, add_zero] at h
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h
    intro e
    have he := product_integrable f (w.integrable e) e
    have hd := product_integrable f (w.integrable d) d
    have hde := product_integrable f (w.integrable d) e
    have hj := (w.integrable e).sub (w.integrable d)
    have hadd := integral_add (hj.norm.const_mul ‖f‖) (hde.sub hd).norm
    simp only [Pi.sub_apply] at hadd
    rw [← integral_const_mul, ← hadd]
    apply integral_mono (he.sub hd).norm ((hj.norm.const_mul _).add (hde.sub hd).norm)
    intro v
    dsimp only [Pi.sub_apply, Pi.add_apply]
    calc
      _ = ‖f (e,v) * (w.k e v - w.k d v) + (f (e,v) * w.k d v - f (d,v) * w.k d v)‖ := by
        congr 1
        ring
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)) _

end Weights

namespace Weights

variable (w : Weights D)

def operator {T : Type*} [TopologicalSpace T] (d : T → D) (s : T → Set ℝ)
    (h : ∀ q : Weights D, Continuous (fun p => ∫ v in s p, q.k (d p) v)) :
    Joint D →L[ℝ] (T →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup _
        (h (w.product f)) (w.bound * ‖f‖) (fun p => (w.product f).value_norm (d p) (s p))
      map_add' := by
        intro f g
        ext p
        change (∫ v in s p, (f (d p,v) + g (d p,v)) * w.k (d p) v) = _
        simp_rw [add_mul]
        exact integral_add ((w.product f).integrable (d p)).integrableOn
          ((w.product g).integrable (d p)).integrableOn
      map_smul' := by
        intro r f
        ext p
        change (∫ v in s p, (r * f (d p,v)) * w.k (d p) v) = _
        simp_rw [mul_assoc]
        exact integral_const_mul _ _ }
    w.bound (fun f => (BoundedContinuousFunction.norm_le
      (mul_nonneg w.bound_nonneg (norm_nonneg _))).mpr
        (fun p => (w.product f).value_norm (d p) (s p)))

def volterra : Joint D →L[ℝ] Joint D :=
  w.operator Prod.fst (fun p => Iic p.2) partial_continuous

def total : Joint D →L[ℝ] (D →ᵇ ℝ) :=
  w.operator id (fun _ => univ) total_continuous

theorem volterra_derivative (f : Joint D) (d : D) {v : ℝ} (hv : ContinuousAt (w.k d) v) :
    HasDerivAt (fun s => w.volterra f (d,s)) (f (d,v) * w.k d v) v := by
  have hi := (w.product f).integrable d
  have he : (fun x => w.volterra f (d,x)) =
      fun x => w.volterra f (d,0) + ∫ y in (0 : ℝ)..x, (w.product f).k d y := by
    funext x
    exact sub_eq_iff_eq_add'.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
  have hc : ContinuousAt ((w.product f).k d) v :=
    (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.mul hv
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _

theorem volterra_atTop (f : Joint D) (d : D) :
    Tendsto (fun v => w.volterra f (d,v)) atTop (𝓝 (w.total f d)) := by
  change Tendsto (fun x => ∫ v in Iic x, (w.product f).k d v) _
    (𝓝 (∫ v in univ, (w.product f).k d v))
  rw [setIntegral_univ]
  exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated ((w.product f).integrable d)

theorem volterra_atBot (f : Joint D) (d : D) :
    Tendsto (fun v => w.volterra f (d,v)) atBot (𝓝 0) := by
  have hi := (w.product f).integrable d
  have h := (aecover_Ioi (μ := volume) (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot))
    |>.integral_tendsto_of_countably_generated hi
  have he (v : ℝ) : w.volterra f (d,v) =
      (∫ x, (w.product f).k d x) - ∫ x in Ioi v, (w.product f).k d x :=
    eq_sub_of_add_eq (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn)
  have h' := h.const_sub (∫ x, (w.product f).k d x)
  simpa only [id_eq, ← he, sub_self] using h'

end Weights

end Sextic.Passage
