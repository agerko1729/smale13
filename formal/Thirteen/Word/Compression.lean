module

public import Thirteen.Word.Curve

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter Set
open scoped Topology

def weight (b r x : ℝ) := (1-r*b*x)*Real.exp (-b*x)
def height (b r x : ℝ) := fall (r * weight b r x)
def compressed (b r x : ℝ) := (r⁻¹ - height b r x)/b
def normalized (b r x : ℝ) := weight b r x * Real.exp (-height b r x)
def duration (r : ℝ) := -Real.log (r^2 * Real.exp (-r⁻¹))

theorem normalized_cont (b : ℝ) :
    Continuous (fun p : ℝ × ℝ => normalized b p.1 p.2) := by
  have h := fall.continuous
  unfold normalized height weight
  fun_prop

@[simp] theorem normalized_zero (b x : ℝ) : normalized b 0 x = Real.exp (-b*x) := by
  simp [normalized, weight, height]

theorem compression {b r x : ℝ} (hb : b ≠ 0) (hr : 0 < r) (hx : 0 < 1-r*b*x) :
    (squeeze b r⁻¹ (duration r)).Flight x (compressed b r x) ∧
    (squeeze b r⁻¹ (-duration r)).Flight (compressed b r x) x ∧
    r⁻¹ - b * compressed b r x = r * normalized b r x := by
  have hxi : 0 < r⁻¹ - b*x := by
    have he : r⁻¹ - b*x = (1-r*b*x)/r := by field_simp
    rw [he]
    positivity
  have hh : 0 < height b r x :=
    fall_pos (mul_pos hr (mul_pos hx (Real.exp_pos _)))
  have hd : Real.exp (-duration r) = r^2 * Real.exp (-r⁻¹) := by
    unfold duration
    rw [neg_neg, Real.exp_log (by positivity)]
  have he : r⁻¹ - b * compressed b r x = height b r x := by
    unfold compressed
    field_simp
    ring
  have ht : rise (height b r x) = r * weight b r x := rise_fall _
  have hxy : rise (r⁻¹ - b * compressed b r x) =
      rise (r⁻¹ - b*x) * Real.exp (-duration r) := by
    rw [he, ht, rise_pos hxi, hd]
    have ha : Real.exp (r⁻¹ - b*x) * Real.exp (-r⁻¹) = Real.exp (-b*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold weight
    rw [← ha]
    field_simp
  refine ⟨squeeze_flight hb hxi hxy, squeeze_flight hb (he.symm ▸ hh) ?_, ?_⟩
  · rw [hxy, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · unfold normalized
    rw [he, ← mul_assoc, ← ht, rise_pos hh, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]

def orbitWord (b u r : ℝ) : List Stage :=
  [squeeze b r⁻¹ (duration r), translate (r*u), squeeze b r⁻¹ (-duration r)]

theorem flight_of_normalized {b r x y u : ℝ} (hb : b ≠ 0) (hr : 0 < r)
    (hx : 0 < 1-r*b*x) (hy : 0 < 1-r*b*y)
    (e : normalized b r y = normalized b r x - b*u) :
    Flights (orbitWord b u r) x y := by
  obtain ⟨xf, _, ex⟩ := compression hb hr hx
  obtain ⟨_, yf, ey⟩ := compression hb hr hy
  have eq : compressed b r y = compressed b r x + r*u := by
    apply mul_left_cancel₀ hb
    rw [e] at ey
    linear_combination ex - ey
  refine ⟨_, xf, compressed b r y, ?_, y, yf, rfl⟩
  rw [eq]
  exact translate_flight _ _

/-- A nearby normalized level exists for every small positive radius. -/
theorem orbit_near {b u x y : ℝ} (hb : b ≠ 0)
    (e : Real.exp (-b*y) = Real.exp (-b*x) - b*u)
    {U : Set ℝ} (hU : U ∈ 𝓝 y) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∃ z, Flights (orbitWord b u r) x z ∧ z ∈ U := by
  obtain ⟨w, hw, hs⟩ := Metric.mem_nhds_iff.mp hU
  let l := y-w/2
  let v := y+w/2
  have hl : l < y := by dsimp [l]; linarith
  have hv : y < v := by dsimp [v]; linarith
  have hd : Icc l v ⊆ U := by
    rintro z ⟨hz₁, hz₂⟩
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [l, v] at *
    constructor <;> linarith
  let F := fun r z => normalized b r z - (normalized b r x - b*u)
  have c₁ (z : ℝ) : Continuous (fun r => F r z) :=
    ((normalized_cont b).comp (continuous_id.prodMk continuous_const)).sub
      (((normalized_cont b).comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  have c₂ (r : ℝ) : Continuous (F r) :=
    ((normalized_cont b).comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have ez (z : ℝ) : F 0 z = Real.exp (-b*z) - Real.exp (-b*y) := by
    simp only [F, normalized_zero, e]
  have hc : F 0 l * F 0 v < 0 := by
    rw [ez, ez]
    rcases lt_or_gt_of_ne hb with h | h
    · exact mul_neg_of_neg_of_pos
        (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hl (neg_pos.mpr h))))
        (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hv (neg_pos.mpr h))))
    · exact mul_neg_of_pos_of_neg
        (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hl (neg_neg_of_pos h))))
        (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hv (neg_neg_of_pos h))))
  have hp (z : ℝ) : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < 1-r*b*z :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp)
  have hp' : ∀ᶠ r in 𝓝 (0 : ℝ), F r l * F r v < 0 :=
    ((c₁ l).mul (c₁ v)).continuousAt.eventually_lt continuousAt_const hc
  filter_upwards [hp x, hp l, hp v, hp'] with r hx h₁ h₂ h₃ hr
  have he : ∃ z ∈ Icc l v, F r z = 0 := by
    rcases mul_neg_iff.mp h₃ with h | h
    · exact intermediate_value_Icc' (hl.trans hv).le (c₂ r).continuousOn ⟨h.2.le, h.1.le⟩
    · exact intermediate_value_Icc (hl.trans hv).le (c₂ r).continuousOn ⟨h.1.le, h.2.le⟩
  obtain ⟨z, hz, eq⟩ := he
  have hpos : 0 < 1-r*b*z := by
    rcases le_total 0 (r*b) with h | h
    · exact lt_of_lt_of_le h₂ (sub_le_sub_left (mul_le_mul_of_nonneg_left hz.2 h) _)
    · exact lt_of_lt_of_le h₁ (sub_le_sub_left (mul_le_mul_of_nonpos_left hz.1 h) _)
  exact ⟨z, flight_of_normalized hb hr hx hpos (sub_eq_zero.mp eq), hd hz⟩

end Thirteen.Word
