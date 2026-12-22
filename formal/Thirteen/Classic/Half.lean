module

public import Thirteen.Classic.Run
public import Thirteen.Classic.Negation

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Sextic.Gap

variable {F : Polynomial ℝ} {μ w σ u l : ℝ}

theorem Excursion.sides (h : Excursion F μ σ u l) : l < F.eval 0 ∧ F.eval 0 < u := by
  obtain ⟨T,hT,U,L,hu,hl,rfl,rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  simpa [profile] using And.intro (hl.below 0 h0) (hu.above 0 h0)

theorem Excursion.run (h : Excursion F μ σ u l) (hμ : 0 < μ) (hw : 0 < w) (hs : σ^2 = 1)
    {V : Hilbert16.Field} (hV : ∀ z, velocity V z = σ • rhs (normalized F μ w) z) :
    Run V 0 (point (axis F μ w u)) (point (axis F μ w l)) := by
  obtain ⟨T,hT,U,L,hu,hl,rfl,rfl⟩ := h
  have hu' := branch_run (F := F) (V := V) (τ := -1) hμ hT hw hs (by norm_num)
    (fun t => by simp) hu.neg (fun z => by simp [hV])
  have hl' := branch_run (F := F) (V := -V) (τ := 1) hμ hT hw hs (by norm_num)
    (fun t => by simp) hl (fun z => by rw [neg_velocity,hV,mul_one,neg_smul])
  have hl'' := hl'.reverse
  simp only [neg_one_mul,neg_neg] at hu'
  simp only [one_mul,neg_neg] at hl''
  apply hu'.join hl''
  left
  have hsn : σ ≠ 0 := by intro h; simp [h] at hs
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hsn (Real.sqrt_pos.mpr (by positivity)).ne')) hw.ne'

theorem axis_anti (F : Polynomial ℝ) (hμ : 0 < μ) (hw : 0 < w) : StrictAnti (axis F μ w) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_left h _) (by positivity)

theorem axis_cont (F : Polynomial ℝ) (μ w : ℝ) : Continuous (axis F μ w) :=
  (continuous_const.sub continuous_id).div_const _

theorem field_transverse {v : ℝ} (h : v < 0) :
    velocity (classicalField (normalized F μ w)) (point v) 0 ≠ 0 := by
  simp [field_eval,rhs,point,normalized_zero,h.ne]

theorem paired_hit {v : ℝ} (hμ : 0 < μ) (hw : 0 < w)
    (hp : Excursion F μ 1 u l) (hm : Excursion F μ (-1) v l) :
    ∃ t f, StrictHit (classicalField (normalized F μ w)) 0
      (axis F μ w u) (axis F μ w v) t f := by
  let V := classicalField (normalized F μ w)
  have h₁ := hp.run (V := V) hμ hw (by norm_num) (by simp [V,field_eval])
  have h₂ := (hm.run (V := -V) hμ hw (by norm_num) (by simp [V,neg_velocity,field_eval])).reverse
  rw [neg_neg] at h₂
  have hden : 0 < w*Real.sqrt μ := by positivity
  have hl : 0 < axis F μ w l := div_pos (sub_pos.mpr hp.sides.1) hden
  have hu : axis F μ w u < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hp.sides.2) hden
  have hv : axis F μ w v < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hm.sides.2) hden
  exact (h₁.join h₂ (Or.inr hl)).strict hu hv (field_transverse hu) (field_transverse hv)

end Thirteen.Classic
