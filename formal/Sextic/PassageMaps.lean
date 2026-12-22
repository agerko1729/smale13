module

public import Sextic.PassageAction
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# The two limiting passage maps

The increasing time variable in the central passage is the manuscript's
variable `v` multiplied by the direction of travel. Both kernels are
even in time. The direction is constant on the crossing patch.

Polynomial evaluation, rational operations with locally nonvanishing
denominators, and the normalized Cauchy density have smooth lifts to the
trajectory Banach space used in `PassageFlow`.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Sextic.Passage

abbrev Liftable (F : ℝ → ℝ → ℝ) (a : ℝ) : Prop := Family.Acts F a

namespace Liftable

variable {F : ℝ → ℝ → ℝ} {a : ℝ}

theorem rational (P Q : Polynomial ℝ) (hq : Q.eval a ≠ 0) :
    Liftable (fun _ x => P.eval x / Q.eval x) a :=
  Family.Acts.rational P Q hq

theorem timeWeight : Liftable (fun v _ => weight v) a := by
  let w := BoundedContinuousFunction.ofNormedAddCommGroup weight continuous_weight 1
    (fun v => by rw [Real.norm_of_nonneg (weight_pos v).le]; exact weight_le_one v)
  exact ⟨fun _ => w, contDiffAt_const, Eventually.of_forall fun _ _ => rfl⟩

theorem flow (hF : Liftable F a) :
    Nonempty (FlowPatch (fun v x => F v x * weight v) a) := by
  obtain ⟨G, hg, he⟩ := hF
  refine exists_flowPatch hg ?_
  filter_upwards [he] with f hf v
  rw [weighted, hf]

end Liftable

/-- Residual denominator after taking the integrable weight out of the Cauchy kernel. -/
def normalized (v w : ℝ) := 1 + (w ^ 2 + -1) * weight v

theorem normalized_lower (v w : ℝ) : min 1 (w ^ 2) ≤ normalized v w := by
  unfold normalized
  rcases le_total 1 (w ^ 2) with hl | hl
  · rw [min_eq_left hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (weight_pos v).le]
  · rw [min_eq_right hl]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (weight_le_one v))]

theorem normalized_eq (v w : ℝ) : normalized v w = (v ^ 2 + w ^ 2) * weight v := by
  unfold normalized weight
  field_simp
  ring

theorem cauchy_flow {f w : ℝ → ℝ} {a : ℝ} (hf : Liftable (fun _ x => f x) a)
    (hw : Liftable (fun _ x => w x) a) (hne : w a ≠ 0) :
    Nonempty (FlowPatch (fun v x => f x * impulse (w x) v) a) := by
  have h : Liftable (fun v x => normalized v (w x)) a :=
    (Family.Acts.scalar 1).add (((hw.pow 2).add (Family.Acts.scalar (-1))).mul Liftable.timeWeight)
  have hl : 0 < min 1 (w a ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hne)
  have hi := h.inv hl (fun v => (normalized_lower v (w a)).trans (le_abs_self _))
  have he (v x : ℝ) : f x * w x * (normalized v (w x))⁻¹ * weight v = f x * impulse (w x) v := by
    rw [normalized_eq, mul_inv_rev, impulse, div_eq_mul_inv]
    calc
      _ = f x * (w x * (v ^ 2 + w x ^ 2)⁻¹) * ((weight v)⁻¹ * weight v) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (weight_pos v).ne', mul_one]
  simpa only [he] using Liftable.flow ((hf.mul hw).mul hi)

theorem direction_eventually {w : ℝ → ℝ} {a : ℝ} (hw : ContinuousAt w a) (hne : w a ≠ 0) :
    ∀ᶠ b in 𝓝 a, w b ≠ 0 ∧ direction (w b) = direction (w a) := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · filter_upwards [hw.eventually (eventually_lt_nhds hn)] with b hb
    exact ⟨hb.ne, by simp [direction, not_lt.mpr hn.le, not_lt.mpr hb.le]⟩
  · filter_upwards [hw.eventually (eventually_gt_nhds hp)] with b hb
    exact ⟨hb.ne', by simp [direction, hp, hb]⟩

/-- Equation (9), divided by ε and in the increasing time coordinate. -/
def centralField (K : ℕ) (W : Polynomial ℝ) (a v x : ℝ) : ℝ :=
  (direction (W.eval (a ^ K)) / K * x ^ (K + 1)) * impulse (W.eval (x ^ K)) v

theorem exists_central {K : ℕ} {W : Polynomial ℝ} {a : ℝ} (hw : W.eval (a ^ K) ≠ 0) :
    Nonempty (FlowPatch (centralField K W a) a) := by
  exact cauchy_flow
    ((Family.Acts.scalar (direction (W.eval (a ^ K)) / K)).mul (Family.Acts.state.pow (K + 1)))
    ((Family.Acts.state.pow K).poly W) hw

/-- The central exit map and energy are differentiated at ε=0 on an
entire neighborhood of entrance labels, in either direction. -/
theorem central_variation {K : ℕ} {W : Polynomial ℝ} {a : ℝ} (hw : W.eval (a ^ K) ≠ 0)
    (P : FlowPatch (centralField K W a) a) :
    ∀ᶠ b in 𝓝 a, P.exitPoint (b,0) = b ∧
      HasDerivAt (fun ε => P.exitPoint (b,ε)) (Real.pi / K * b ^ (K + 1)) 0 ∧
      ∀ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d b →
        HasDerivAt (fun ε => g (P.exitPoint (b,ε))) (Real.pi / K * (d * b ^ (K + 1))) 0 := by
  have hc : ContinuousAt (fun x : ℝ => W.eval (x ^ K)) a :=
    (W.continuous.comp (continuous_id.pow K)).continuousAt
  filter_upwards [P.zero_variation, direction_eventually hc hw] with b hb hd
  have hi : (∫ v, centralField K W a v b) = Real.pi / K * b ^ (K + 1) := by
    unfold centralField
    rw [integral_const_mul, ← hd.2]
    calc
      _ = (direction (W.eval (b ^ K)) * ∫ v, impulse (W.eval (b ^ K)) v) /
        K * b ^ (K + 1) := by ring
      _ = _ := by rw [oriented_integral_impulse hd.1]
  rw [hi] at hb
  refine ⟨hb.2.1, hb.2.2, ?_⟩
  intro g d hg
  have hh := hg.comp_of_eq 0 hb.2.2 hb.2.1.symm
  convert! hh using 1
  ring

/-- Equation (10) in increasing time. Here `q` is the energy derivative `g'`. -/
def outerField (K : ℕ) (S : Polynomial ℝ) (q : ℝ → ℝ) (a v x : ℝ) : ℝ :=
  (-direction (q a) / (2 * K) * (S.eval x / q x)) * weight v

theorem exists_outer {K : ℕ} {S : Polynomial ℝ} {q : ℝ → ℝ} {a : ℝ}
    (hq : Liftable (fun _ x => q x) a) (hne : q a ≠ 0) :
    Nonempty (FlowPatch (outerField K S q a) a) :=
  Liftable.flow ((Family.Acts.scalar (-direction (q a) / (2 * K))).mul
    ((Family.Acts.state.poly S).div hq hne))

theorem outer_variation {K : ℕ} {S : Polynomial ℝ} {q : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt q a) (hne : q a ≠ 0)
    (P : FlowPatch (outerField K S q a) a) :
    ∀ᶠ b in 𝓝 a, P.exitPoint (b,0) = b ∧
      ∀ g : ℝ → ℝ, HasDerivAt g (q b) b →
        HasDerivAt (fun ε => g (P.exitPoint (b,ε)))
          (-Real.pi / (2 * K) * direction (q b) * S.eval b) 0 := by
  filter_upwards [P.zero_variation, direction_eventually hc hne] with b hb hd
  refine ⟨hb.2.1, ?_⟩
  intro g hg
  have hh := hg.comp_of_eq 0 hb.2.2 hb.2.1.symm
  convert! hh using 1
  unfold outerField
  rw [integral_const_mul, integral_weight, ← hd.2]
  calc
    _ = -Real.pi / (2 * K) * direction (q b) * S.eval b * (q b * (q b)⁻¹) := by
      rw [mul_inv_cancel₀ hd.1, mul_one]
    _ = _ := by ring

end Sextic.Passage
