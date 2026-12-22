module

public import Sextic.PassageCutoff
public import Sextic.PassageFamily
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Extracting finite and infinite crossing maps on a shrinking strip. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

namespace Strip

abbrev Width (δ : ℝ) := Icc (0 : ℝ) δ

/-- Use `d = r^8`, so the physical half-width is `r²`. Exponent six
corresponds to `d/h_d`, exponent thirty to `μ/h_d`. -/
def powerScale {δ : ℝ} (hδ : δ ≤ 1) (k : ℕ) : Scale (Width δ) where
  b r := (r : ℝ) ^ k
  r r := r
  b_cont := continuous_subtype_val.pow k
  r_cont := continuous_subtype_val
  b_mem r := ⟨pow_nonneg r.2.1 _, pow_le_one₀ r.2.1 (r.2.2.trans hδ)⟩
  r_mem r := ⟨r.2.1, r.2.2.trans hδ⟩
  zero r h := by contrapose! h; exact pow_ne_zero _ h

def offset (k : ℕ) (s r v : ℝ) : ℝ :=
  r ^ 2 * max (-1) (min 1 (s * (r ^ k * v)))

theorem offset_bound (k : ℕ) (s r v : ℝ) : |offset k s r v| ≤ r ^ 2 := by
  unfold offset
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem offset_inside {k : ℕ} {s r v : ℝ} (hs : |s| = 1) (hr : 0 ≤ r)
    (hv : v ∈ region (r ^ k)) : offset k s r v = s * r ^ (k + 2) * v := by
  have h : |s * (r ^ k * v)| ≤ 1 := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (pow_nonneg hr _)]
    exact hv
  rw [offset, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1, pow_add]
  ring

theorem continuous_offset {T : Type*} [TopologicalSpace T] {r v : T → ℝ}
    (hr : Continuous r) (hv : Continuous v) (k : ℕ) (s : ℝ) :
    Continuous (fun t => offset k s (r t) (v t)) :=
  (hr.pow 2).mul (continuous_const.max (continuous_const.min
    (continuous_const.mul ((hr.pow k).mul hv))))

private theorem continuousAt_indicator {v b : ℝ} (hv : b * |v| ≠ 1)
    {f : ℝ → ℝ} (hf : ContinuousAt f v) : ContinuousAt ((region b).indicator f) v := by
  have h : ContinuousAt (fun x : ℝ => b * |x|) v := continuousAt_const.mul continuousAt_id.abs
  rcases lt_or_gt_of_ne hv with hv | hv
  · apply hf.congr_of_eventuallyEq
    filter_upwards [h.eventually (eventually_lt_nhds hv)] with x hx
    exact indicator_of_mem (show x ∈ region b from hx.le) f
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h.eventually (eventually_gt_nhds hv)] with x hx
    exact indicator_of_notMem (show x ∉ region b from not_le.mpr hx) f

private theorem constant_on {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hc : Continuous f)
    (hd : ∀ v ∈ interior s, HasDerivAt f 0 v) {v w : ℝ} (hv : v ∈ s) (hw : w ∈ s) (h : v ≤ w) :
    f v = f w := by
  have hm := monotoneOn_of_deriv_nonneg hs hc.continuousOn
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv.ge)
  have ha := antitoneOn_of_deriv_nonpos hs hc.continuousOn
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv.le)
  exact le_antisymm (hm hv hw h) (ha hv hw h)

theorem endpoints {f : ℝ → ℝ} {b a x : ℝ} (hb : 0 < b) (hc : Continuous f)
    (h₁ : Tendsto f atBot (𝓝 a)) (h₂ : Tendsto f atTop (𝓝 x))
    (hd : ∀ v, 1 < b * |v| → HasDerivAt f 0 v) :
    f (-b⁻¹) = a ∧ f b⁻¹ = x := by
  have h₃ : ∀ v ∉ Icc (-b⁻¹) b⁻¹, HasDerivAt f 0 v := by
    rw [← region_pos hb]
    exact fun v hv => hd v (not_le.mp hv)
  constructor
  · apply tendsto_nhds_unique _ h₁
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-b⁻¹)] with v hv
    refine (constant_on (convex_Iic (-b⁻¹)) hc ?_ hv (mem_Iic.mpr le_rfl) hv).symm
    rw [interior_Iic]
    exact fun u hu => h₃ u (fun h => (not_le.mpr hu) h.1)
  · apply tendsto_nhds_unique _ h₂
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b⁻¹] with v hv
    refine constant_on (convex_Ici b⁻¹) hc ?_ (mem_Ici.mpr le_rfl) hv hv
    rw [interior_Ici]
    exact fun u hu => h₃ u (fun h => (not_le.mpr hu) h.2)

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
variable {S : Scale D} {F G H : D × ℝ → ℝ → ℝ} {a : ℝ}

theorem finite_ode (P : Family.Patch S.main S.error F G H a) :
    ∀ᶠ p in 𝓝 (a,0,0), ∀ d : D, 0 < S.b d →
      P.state p (d,-(S.b d)⁻¹) = p.1 ∧ P.state p (d,(S.b d)⁻¹) = P.exitPoint p d ∧
      ∀ v, S.b d * |v| < 1 →
        HasDerivAt (fun s => P.state p (d,s))
          (p.2.1 * (F (d,v) (P.state p (d,v)) * weight v +
            G (d,v) (P.state p (d,v)) * (S.r d * S.b d)) +
            p.2.2 * (H (d,v) (P.state p (d,v)) * (S.r d * S.b d))) v := by
  filter_upwards [P.solves] with p hp d hd
  obtain ⟨h₁,h₂,h₃⟩ := hp d
  have h (v : ℝ) (hv : S.b d * |v| ≠ 1) := h₃ v
    (continuousAt_indicator hv continuous_weight.continuousAt)
    (continuousAt_indicator hv continuousAt_const)
  have hf : Continuous (fun s => P.state p (d,s)) :=
    (P.state p).continuous.comp (continuous_const.prodMk continuous_id)
  have hz (v : ℝ) (hv : 1 < S.b d * |v|) : HasDerivAt (fun s => P.state p (d,s)) 0 v := by
    have hv' : v ∉ region (S.b d) := not_le.mpr hv
    simpa only [Scale.main, Scale.error, impulseWeight, errorWeight, indicator_of_notMem hv',
      mul_zero, add_zero] using h v hv.ne'
  obtain ⟨hl,hr⟩ := endpoints hd hf h₁ h₂ hz
  refine ⟨hl, hr, fun v hv => ?_⟩
  have hv' : v ∈ region (S.b d) := hv.le
  simpa only [Scale.main, Scale.error, impulseWeight, errorWeight, indicator_of_mem hv']
    using h v hv.ne

end Strip

namespace Strip

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
variable {S : Scale D} {F G H : D × ℝ → ℝ → ℝ} {a : ℝ}

/-- Identify the limiting width with the independently constructed flow
by uniqueness on a neighborhood of the constant trajectory. -/
theorem limit_exit (P : Family.Patch S.main S.error F G H a)
    {d : D} (hd : S.b d = 0) {L : ℝ → ℝ → ℝ} (Q : FlowPatch L a)
    (hl : ∀ᶠ f : Joint D in 𝓝 (Family.flat _ a), ∀ v,
      F (d,v) (f (d,v)) * weight v = L v (f (d,v))) :
    ∀ᶠ p in 𝓝 (a,0,0), P.exitPoint p d = Q.exitPoint (p.1,p.2.1) := by
  let g : C(ℝ, D × ℝ) := ⟨fun v => (d,v), continuous_const.prodMk continuous_id⟩
  let X := fun p => (P.state p).compContinuous g
  have hx : X (a,0,0) = constant a := by
    ext v
    change P.state (a,0,0) (d,v) = constant a v
    rw [P.state_zero, Family.flat_apply, constant_apply]
  have hc : ContinuousAt X (a,0,0) :=
    BoundedContinuousFunction.continuous_compContinuous g |>.continuousAt.comp P.state_smooth.continuousAt
  have hu : Tendsto (fun p : Family.Params => (X p,p.2.1)) (𝓝 (a,0,0)) (𝓝 (constant a,0)) := by
    rw [← hx]
    exact hc.prodMk continuousAt_snd.fst
  have hh : ContinuousAt (fun p : Family.Params => (p.1,p.2.1)) (a,0,0) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  have ht := P.state_zero ▸ P.state_smooth.continuousAt.tendsto
  filter_upwards [P.solves, hu.eventually Q.unique_local, hh.eventually Q.solves, ht.eventually hl]
    with p hp huniq hq hlim
  obtain ⟨h₁,h₂,h₃⟩ := hp d
  have hm : S.main.k d = weight := by simp [Scale.main, impulseWeight, hd]
  have he : S.error.k d = 0 := by simp [Scale.error, hd]
  rw [hm, he] at h₃
  have hv (v : ℝ) : HasDerivAt (X p) (p.2.1 * L v (X p v)) v := by
    change HasDerivAt (fun v => P.state p (d,v)) (p.2.1 * L v (P.state p (d,v))) v
    simpa only [Pi.zero_apply, mul_zero, add_zero, hlim] using
      h₃ v continuous_weight.continuousAt continuousAt_const
  have heq : X p = Q.state (p.1,p.2.1) := huniq p.1 h₁ hv
  change Tendsto (X p) _ _ at h₂
  rw [heq] at h₂
  exact tendsto_nhds_unique h₂ hq.2.1

end Strip

end Sextic.Passage
