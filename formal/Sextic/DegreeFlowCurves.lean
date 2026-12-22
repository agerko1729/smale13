module

public import Sextic.Orbit.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/LocalFlow/Curves.lean. -/

/-! # Integration and rescaling on a Banach space of continuous curves -/

noncomputable section
namespace Hilbert16.LocalFlow

open Set Filter MeasureTheory
open scoped Topology Interval

abbrev I := Icc (-1 : ℝ) 1
abbrev Curve := C(I, Plane)

def clamp : ℝ → I := projIcc (-1) 1 (by norm_num)

@[simp] theorem clamp_val (s : I) : clamp (s : ℝ) = s := projIcc_of_mem _ s.property

theorem clamp_of_mem {s : ℝ} (h : s ∈ I) : clamp s = ⟨s, h⟩ := projIcc_of_mem _ h

def extend (q : Curve) (s : ℝ) : Plane := q (clamp s)

theorem continuous_extend (q : Curve) : Continuous (extend q) :=
  q.continuous.comp continuous_projIcc

def constant : Plane →L[ℝ] Curve where
  toFun x := ContinuousMap.const I x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_const'

def primitive (q : Curve) (s : ℝ) : Plane := ∫ x in (0 : ℝ)..s, extend q x

theorem primitive_hasDerivAt (q : Curve) (s : ℝ) :
    HasDerivAt (primitive q) (extend q s) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend q).intervalIntegrable _ _)
    (continuous_extend q).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_extend q).continuousAt

def integralMap : Curve →ₗ[ℝ] Curve where
  toFun q := ⟨fun s => primitive q s,
    (continuous_iff_continuousAt.mpr fun s => (primitive_hasDerivAt q s).continuousAt).comp
      continuous_subtype_val⟩
  map_add' q r := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((continuous_extend q).intervalIntegrable _ _)
      ((continuous_extend r).intervalIntegrable _ _)
  map_smul' c q := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul c (extend q)

/-- Indefinite integration with lower limit zero, as a bounded linear operator. -/
def volterra : Curve →L[ℝ] Curve := integralMap.mkContinuous 1 <| by
  intro q
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  have h : ‖∫ x in (0 : ℝ)..(s : ℝ), extend q x‖ ≤ ‖q‖ * |(s : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => q.norm_coe_le_norm (clamp x)
  rw [sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

theorem volterra_apply (q : Curve) (s : I) : volterra q s = primitive q s := rfl

theorem extend_volterra {s : ℝ} (hs : s ∈ I) (q : Curve) :
    extend (volterra q) s = primitive q s := by
  rw [extend, clamp_of_mem hs, volterra_apply]

def rescale (c : ℝ) (q : Curve) : Curve :=
  ⟨fun s => extend q (c * (s : ℝ)),
    (continuous_extend q).comp (continuous_const.mul continuous_subtype_val)⟩

theorem dist_rescale_constant (c : ℝ) (q : Curve) (p : Plane) :
    dist (rescale c q) (constant p) ≤ dist q (constant p) := by
  rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun s => (q - constant p).norm_coe_le_norm (clamp (c * (s : ℝ)))

/-- A time contraction commutes with integration up to its scalar factor.
This includes negative factors and the degenerate contraction to zero. -/
theorem rescale_volterra (q : Curve) {c : ℝ} (hc : |c| ≤ 1) :
    rescale c (volterra q) = c • volterra (rescale c q) := by
  apply ContinuousMap.ext
  intro s
  have hcs : c * (s : ℝ) ∈ I := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr s.property)).trans hc
  change extend (volterra q) (c * (s : ℝ)) = c • primitive (rescale c q) s
  rw [extend_volterra hcs]
  have heq : primitive (rescale c q) s = ∫ x in (0 : ℝ)..(s : ℝ), extend q (c * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ I := uIcc_subset_Icc (show (0 : ℝ) ∈ I by norm_num [I]) s.property hx
    rw [extend, clamp_of_mem hx']
    rfl
  rw [heq, intervalIntegral.smul_integral_comp_mul_left, mul_zero]
  rfl

end Hilbert16.LocalFlow
