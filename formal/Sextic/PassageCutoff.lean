module

public import Sextic.PassageWeights

@[expose] public section

/-!
# Time weights for shrinking strips

Write `b` for the reciprocal of the rescaled half-width. At `b=0`
the region is the whole line. The error weight `r*b` inside the strip
has mass `2*r` for positive widths and vanishes at the limiting width.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Sextic.Passage

namespace Strip

def region (b : ℝ) := {v : ℝ | b * |v| ≤ 1}

theorem measurable_region (b : ℝ) : MeasurableSet (region b) :=
  measurableSet_le (measurable_const.mul continuous_abs.measurable) measurable_const

@[simp] theorem region_zero : region 0 = univ := by ext; simp [region]

theorem region_pos {b : ℝ} (hb : 0 < b) : region b = Icc (-b⁻¹) b⁻¹ := by
  ext v
  rw [region, mem_ofPred_eq, mem_Icc, ← abs_le, ← one_div, le_div_iff₀ hb, mul_comm]

private theorem ae_ne (x : ℝ) : ∀ᵐ v : ℝ, v ≠ x := by simp [ae_iff]

theorem region_stable (b : ℝ) :
    ∀ᵐ v : ℝ, ∀ᶠ c in 𝓝 b, (v ∈ region c ↔ v ∈ region b) := by
  filter_upwards [ae_ne b⁻¹, ae_ne (-b⁻¹)] with v hv hv'
  have h : b * |v| ≠ 1 := by
    intro he
    have h' : |v| = b⁻¹ := eq_inv_of_mul_eq_one_right he
    rcases le_total 0 v with hp | hn
    · exact hv (by simpa [abs_of_nonneg hp] using h')
    · rw [abs_of_nonpos hn] at h'
      exact hv' (by linarith)
  have hc : ContinuousAt (fun c : ℝ => c * |v|) b := continuousAt_id.mul continuousAt_const
  rcases lt_or_gt_of_ne h with hl | hr
  · filter_upwards [hc.eventually (eventually_lt_nhds hl)] with c h'
    exact iff_of_true h'.le hl.le
  · filter_upwards [hc.eventually (eventually_gt_nhds hr)] with c h'
    exact iff_of_false (not_le_of_gt h') (not_le_of_gt hr)

def impulseWeight (b : ℝ) := (region b).indicator weight
def errorWeight (b r : ℝ) := (region b).indicator (fun _ => r * b)

theorem impulse_integrable (b : ℝ) : Integrable (impulseWeight b) :=
  weight_integrable.indicator (measurable_region b)

theorem impulse_norm (b v : ℝ) : ‖impulseWeight b v‖ ≤ weight v := by
  by_cases h : v ∈ region b
  · simp [impulseWeight, h, abs_of_pos (weight_pos v)]
  · simp [impulseWeight, h, (weight_pos v).le]

theorem impulse_varies (b : ℝ) :
    Tendsto (fun c => ∫ v, ‖impulseWeight c v - impulseWeight b v‖) (𝓝 b) (𝓝 0) := by
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => weight v + weight v)
    ?_ ?_ (weight_integrable.add weight_integrable) ?_
  · exact Eventually.of_forall fun c => ((impulse_integrable c).sub
      (impulse_integrable b)).norm.aestronglyMeasurable
  · refine Eventually.of_forall fun c => Eventually.of_forall fun v => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (impulse_norm _ _) (impulse_norm _ _))
  · filter_upwards [region_stable b] with v hv
    apply tendsto_const_nhds.congr'
    filter_upwards [hv] with c hc
    by_cases hs : v ∈ region b
    · simp [impulseWeight, hs, hc.mpr hs]
    · simp [impulseWeight, hs, mt hc.mp hs]

@[simp] theorem error_zero (r : ℝ) : errorWeight 0 r = 0 := by ext; simp [errorWeight]

theorem error_integrable {b : ℝ} (hb : 0 ≤ b) (r : ℝ) : Integrable (errorWeight b r) := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [error_zero]
    exact integrable_zero ℝ ℝ volume
  rw [errorWeight, region_pos hb]
  exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem error_mass {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    (∫ v, ‖errorWeight b r v‖) = 2 * r := by
  have h (v : ℝ) : ‖errorWeight b r v‖ = errorWeight b r v := by
    rw [Real.norm_of_nonneg]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hr hb.le) _
  simp_rw [h, errorWeight, region_pos hb]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (neg_le_self (inv_nonneg.mpr hb.le))]
  field_simp
  ring

theorem error_mass_le {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (∫ v, ‖errorWeight b r v‖) ≤ 2 * r := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [hr]
  · exact (error_mass hb hr).le

end Strip

namespace Strip

structure Scale (D : Type*) [TopologicalSpace D] where
  b : D → ℝ
  r : D → ℝ
  b_cont : Continuous b
  r_cont : Continuous r
  b_mem : ∀ d, b d ∈ Icc 0 1
  r_mem : ∀ d, r d ∈ Icc 0 1
  zero : ∀ d, b d = 0 → r d = 0

namespace Scale

variable {D : Type*} [TopologicalSpace D] (S : Scale D)

def main : Weights D where
  k d := impulseWeight (S.b d)
  integrable d := impulse_integrable _
  bound := Real.pi
  bound_nonneg := Real.pi_pos.le
  mass_le d := by
    rw [← integral_weight]
    exact integral_mono (impulse_integrable _).norm weight_integrable (impulse_norm _)
  varies d := (impulse_varies (S.b d)).comp (S.b_cont.tendsto d)

private theorem error_bound {d : D} {c : ℝ} (h : c ≤ S.b d) (v : ℝ) :
    ‖errorWeight (S.b d) (S.r d) v‖ ≤ (region c).indicator (fun _ => (1 : ℝ)) v := by
  by_cases hv : v ∈ region (S.b d)
  · have hc : v ∈ region c := (mul_le_mul_of_nonneg_right h (abs_nonneg v)).trans hv
    rw [errorWeight, indicator_of_mem hv, indicator_of_mem hc,
      Real.norm_of_nonneg (mul_nonneg (S.r_mem d).1 (S.b_mem d).1)]
    exact (mul_le_of_le_one_left (S.b_mem d).1 (S.r_mem d).2).trans (S.b_mem d).2
  · rw [errorWeight, indicator_of_notMem hv, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

variable [FirstCountableTopology D]

theorem error_varies (d : D) :
    Tendsto (fun e => ∫ v, ‖errorWeight (S.b e) (S.r e) v - errorWeight (S.b d) (S.r d) v‖)
      (𝓝 d) (𝓝 0) := by
  rcases (S.b_mem d).1.eq_or_lt with h | h
  · have hr := S.zero d h.symm
    have ht := (S.r_cont.tendsto d).const_mul 2
    rw [hr, mul_zero] at ht
    simp_rw [← h, error_zero, Pi.zero_apply, sub_zero]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun e => error_mass_le (S.b_mem e).1 (S.r_mem e).1) ht
  · let c := S.b d / 2
    have hc : 0 < c := half_pos h
    have hc' : c < S.b d := half_lt_self h
    let g := (region c).indicator (fun _ => (1 : ℝ))
    have hg : Integrable g := by
      unfold g
      rw [region_pos hc]
      exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun v => g v + g v)
      ?_ ?_ (hg.add hg) ?_
    · exact Eventually.of_forall fun e => ((error_integrable (S.b_mem e).1 _).sub
        (error_integrable (S.b_mem d).1 _)).norm.aestronglyMeasurable
    · filter_upwards [(S.b_cont.tendsto d).eventually (eventually_gt_nhds hc')] with e he
      refine Eventually.of_forall fun v => ?_
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (S.error_bound he.le v) (S.error_bound hc'.le v))
    · filter_upwards [region_stable (S.b d)] with v hv
      have he : ContinuousAt (fun e => errorWeight (S.b e) (S.r e) v) d := by
        by_cases hin : v ∈ region (S.b d)
        · apply (S.r_cont.mul S.b_cont).continuousAt.congr_of_eventuallyEq
          filter_upwards [(S.b_cont.tendsto d).eventually hv] with e he
          exact indicator_of_mem (he.mpr hin) _
        · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
          filter_upwards [(S.b_cont.tendsto d).eventually hv] with e he
          exact indicator_of_notMem (mt he.mp hin) _
      simpa only [sub_self, norm_zero] using (he.tendsto.sub_const (errorWeight (S.b d) (S.r d) v)).norm

def error : Weights D where
  k d := errorWeight (S.b d) (S.r d)
  integrable d := error_integrable (S.b_mem d).1 _
  bound := 2
  bound_nonneg := by norm_num
  mass_le d := (error_mass_le (S.b_mem d).1 (S.r_mem d).1).trans (by linarith [(S.r_mem d).2])
  varies d := S.error_varies d

end Scale

end Strip

end Sextic.Passage
