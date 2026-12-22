module

public import Thirteen.Lie.Run
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Filter Topology

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

namespace Equation

/-- Triangular augmentation of a quadratic integral equation,
with identity derivative at the origin. -/
def map (D : E →L[ℝ] E) (v : E × E × E) : E × E × E :=
  (v.1, v.2.1, v.2.2 + v.1 * (D v.2.2 * (1+v.2.2) + D 1 * v.2.2) + v.2.1 * v.2.2)

theorem map_zero (D : E →L[ℝ] E) : map D 0 = 0 := by simp [map]

theorem map_diff (D : E →L[ℝ] E) :
    HasStrictFDerivAt (𝕜 := ℝ) (map D) (ContinuousLinearEquiv.refl ℝ (E × E × E)) 0 := by
  have hv := hasStrictFDerivAt_id (𝕜 := ℝ) (0 : E × E × E)
  have ha := hv.fst
  have hb := hv.snd.fst
  have hy := hv.snd.snd
  have hz := (D.hasStrictFDerivAt.comp _ hy).mul (hy.const_add 1)
  have hf := (hy.add (ha.mul (hz.add (hy.const_mul (D 1))))).add (hb.mul hy)
  convert ha.prodMk (hb.prodMk hf) using 1
  · rfl
  · ext <;> simp


theorem solve [CompleteSpace E] (D : E →L[ℝ] E) {a b : ℝ → E}
    (ha : Tendsto a right (𝓝 0)) (hb : Tendsto b right (𝓝 0)) :
    ∃ d : ℝ → E, Tendsto d right (𝓝 1) ∧
      ∀ᶠ t in right, d t = 1 - (a t * D (d t) + b t) * d t := by
  let v := fun t => (a t,b t,-(a t * D 1 + b t))
  have hv : Tendsto v right (𝓝 (map D 0)) := by
    simpa [v,map] using ha.prodMk_nhds (hb.prodMk_nhds ((ha.mul_const (D 1)).add hb).neg)
  have h := map_diff D
  let w := h.localInverse (map D) _ 0 ∘ v
  have hw : Tendsto w right (𝓝 0) := by
    simpa only [h.localInverse_apply_image] using h.localInverse_continuousAt.tendsto.comp hv
  have e := hv.eventually h.eventually_right_inverse
  refine ⟨fun t => 1 + (w t).2.2,by simpa using hw.snd_nhds.snd_nhds.const_add 1,?_⟩
  filter_upwards [e] with t ht
  change map D (w t) = v t at ht
  simp only [map,v,Prod.mk.injEq] at ht
  obtain ⟨e₁,e₂,e₃⟩ := ht
  rw [e₁,e₂] at e₃
  rw [map_add]
  linear_combination e₃


/-- The nth polynomial approximation to the reciprocal in the integral equation. -/
def approx (D : E →L[ℝ] E) (τ : ℝ) (a b : E) : ℕ → E
  | 0 => 1
  | n+1 =>
    let w := approx D τ a b n
    1 - τ • ((a * D w + b) * w)

theorem approx_zero (D : E →L[ℝ] E) (a b : E) (n : ℕ) :
    approx D 0 a b n = 1 := by cases n <;> simp [approx]

variable (D : E →L[ℝ] E) {τ : ℝ → ℝ} {a b c d : ℝ → E} {a₀ b₀ : E}

theorem get_limit {u : ℝ → E} {v : E} (h : Tendsto u right (𝓝 v)) :
    Tendsto (fun t => D (u t)) right (𝓝 (D v)) :=
  (D.continuous.tendsto _).comp h

theorem approx_limit (hτ : Tendsto τ right (𝓝 0)) (ha : Tendsto a right (𝓝 a₀))
    (hb : Tendsto b right (𝓝 b₀)) (n : ℕ) :
    Tendsto (fun t => approx D (τ t) (a t) (b t) n) right (𝓝 1) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    simpa [approx] using (hτ.smul (((ha.mul (get_limit D ih)).add hb).mul ih)).const_sub 1

/-- Each substitution of the polynomial recurrence gains one order of accuracy. -/
theorem gain (hτ : Tendsto τ right (𝓝 0)) (ha : Tendsto a right (𝓝 a₀))
    (hb : Tendsto b right (𝓝 b₀)) (hd : Tendsto d right (𝓝 1)) (hc : Tendsto c right (𝓝 0))
    (n : ℕ) (eqn : ∀ᶠ t in right, d t =
      1 - (τ t • (a t * D (d t) + b t) + (τ t)^n • c t) * d t) :
    ∃ e : ℝ → E, Tendsto e right (𝓝 0) ∧
      ∀ᶠ t in right, d t = approx D (τ t) (a t) (b t) n + (τ t)^n • e t := by
  induction n generalizing c with
  | zero => exact ⟨fun t => d t-1,by simpa using hd.sub_const 1,by simp [approx]⟩
  | succ n ih =>
    obtain ⟨e,he,ee⟩ := ih (c := fun t => τ t • c t) (by simpa using hτ.smul hc)
      (by simpa only [pow_succ,mul_smul] using eqn)
    let w := fun t => approx D (τ t) (a t) (b t) n
    let k := fun t => -((a t * D (e t) + c t) * d t + (a t * D (w t) + b t) * e t)
    have hw := approx_limit D hτ ha hb n
    have hk : Tendsto k right (𝓝 0) := by
      simpa [k,w] using ((((ha.mul (get_limit D he)).add hc).mul hd).add
        (((ha.mul (get_limit D hw)).add hb).mul he)).neg
    refine ⟨k,hk,?_⟩
    filter_upwards [eqn,ee] with t ht et
    dsimp only [k,w,approx]
    rw [et,map_add,map_smul] at ht
    rw [et]
    simp only [Algebra.smul_def, pow_succ, map_mul] at *
    linear_combination ht

theorem match_solution [CompleteSpace E]
    (hτ : Tendsto τ right (𝓝 0)) (ha : Tendsto a right (𝓝 a₀))
    (hb : Tendsto b right (𝓝 b₀)) (hc : Tendsto c right (𝓝 0)) (n : ℕ) :
    ∃ d e : ℝ → E, Tendsto d right (𝓝 1) ∧ Tendsto e right (𝓝 0) ∧
      ∀ᶠ t in right,
        d t = 1 - (τ t • (a t * D (d t) + b t) + (τ t)^n • c t) * d t ∧
        d t = approx D (τ t) (a t) (b t) n + (τ t)^n • e t := by
  obtain ⟨d,hd,ed⟩ := solve D (a := fun t => τ t • a t)
    (b := fun t => τ t • b t + (τ t)^n • c t)
    (by simpa using hτ.smul ha) (by simpa using (hτ.smul hb).add ((hτ.pow n).smul hc))
  simp only [smul_mul_assoc,← add_assoc,← smul_add] at ed
  obtain ⟨e,he,ee⟩ := gain D hτ ha hb hd hc n ed
  exact ⟨d,e,hd,he,ed.and ee⟩

end Equation

end
end Thirteen.Lie
