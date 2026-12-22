module

public import Thirteen.Classic.Normalization
public import Thirteen.Classic.Branch
public import Sextic.GapArc

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Sextic.Gap

def axis (F : Polynomial ℝ) (μ w y : ℝ) := (F.eval 0 - y)/(w*Real.sqrt μ)

def place (F : Polynomial ℝ) (μ w x y : ℝ) : Plane :=
  ![-x/w, axis F μ w y]

def turn (F : Polynomial ℝ) (μ w σ T : ℝ) :=
  place F μ w (σ*Real.sqrt (2*T)) (profile F σ T)

theorem place_axis (F : Polynomial ℝ) (μ w y : ℝ) : place F μ w 0 y = point (axis F μ w y) := by
  simp [place,point]

/-- Travel from the axis to the turning point. The signs determine whether
the normalized field or its negative is traversed. -/
theorem branch_run {F : Polynomial ℝ} {μ T w σ τ : ℝ} {P L : ℝ → ℝ} {V : Hilbert16.Field}
    (hμ : 0 < μ) (hT : 0 < T) (hw : 0 < w) (hs : σ^2 = 1) (ht : τ^2 = 1)
    (hP : ∀ t, P t = τ * profile F σ t) (hl : Lower μ T P L)
    (hV : ∀ z, velocity V z = (-σ*τ) • rhs (normalized F μ w) z) :
    Run V 0 (point (axis F μ w (τ*L 0))) (turn F μ w σ T) := by
  have hPc : Continuous P := by
    rw [show P = fun t => τ * profile F σ t from funext hP]
    unfold profile
    exact continuous_const.mul (F.continuous.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).sqrt)))
  obtain ⟨B⟩ := branch_exists hμ hT hPc.continuousOn hl
  have he : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hs' : σ ≠ 0 := by intro h; simp [h] at hs
  let y := fun s => s + L 0 - B.r s
  let z := fun s => place F μ w (σ*B.r s) (τ*y s)
  let d := fun s => τ * F.eval (σ*B.r s) - y s
  let k := fun s => d s + μ*B.r s
  let c := fun s => Real.sqrt μ / k s
  have hgap (s) (h : s ∈ Icc 0 B.S) : P (halfSq (B.r s)) - L (halfSq (B.r s)) = d s := by
    rw [hP,profile,radius_hs (B.nonneg s h),B.ordinate s h]
  have hk (s) (h : s ∈ Icc 0 B.S) : 0 < k s := by
    simpa only [hgap s h] using B.regular s h
  have hD (s) (h : s ∈ Icc 0 B.S) : HasDerivAt B.r (d s/k s) s := by
    simpa only [hgap s h] using B.tangent s h
  have hz₀ : z 0 = point (axis F μ w (τ*L 0)) := by
    simp [z,y,B.start,place_axis]
  have hz₁ : z B.S = turn F μ w σ T := by
    have h : y B.S = P T := by
      dsimp only [y]
      rw [← B.ordinate _ ⟨B.length.le,le_rfl⟩,B.finish,hs_radius hT.le,hl.peak]
    simp only [z,turn,B.finish,h,hP,← mul_assoc,← pow_two,ht,one_mul]
  have hcont : ContinuousOn c (Icc 0 B.S) := by
    have hb : ContinuousOn B.r (Icc 0 B.S) :=
      fun s hs' => (hD s hs').continuousAt.continuousWithinAt
    have hy : ContinuousOn y (Icc 0 B.S) := (continuousOn_id.add continuousOn_const).sub hb
    have hd : ContinuousOn d (Icc 0 B.S) :=
      (continuousOn_const.mul (F.continuous.comp_continuousOn (continuousOn_const.mul hb))).sub hy
    exact continuousOn_const.div (hd.add (continuousOn_const.mul hb)) (fun s h => (hk s h).ne')
  have hder (s : ℝ) (h : s ∈ Icc 0 B.S) : HasDerivAt z (c s • velocity V (z s)) s := by
    have hkn := (hk s h).ne'
    have hyr := ((hasDerivAt_id' s).add_const (L 0)).fun_sub (hD s h)
    have ha : z s 1 - (normalized F μ w).eval (z s 0) = τ*d s/(w*Real.sqrt μ) := by
      rw [normalized_eval]
      change axis F μ w (τ*y s) - (F.eval 0 - F.eval (-w*(-(σ*B.r s)/w)))/(w*Real.sqrt μ) = _
      rw [show -w*(-(σ*B.r s)/w) = σ*B.r s by field_simp]
      unfold axis d
      rw [← sub_div]
      congr 1
      linear_combination -F.eval (σ*B.r s) * ht
    rw [hV]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · refine (((hD s h).const_mul σ).fun_neg.div_const w).congr_deriv ?_
      change _ = c s * ((-σ*τ) * (z s 1 - (normalized F μ w).eval (z s 0)))
      rw [ha]
      dsimp only [c]
      field_simp
      rw [ht]
      ring
    · refine (((hasDerivAt_const s (F.eval 0)).fun_sub (hyr.const_mul τ)).div_const
        (w*Real.sqrt μ)).congr_deriv ?_
      change _ = c s * ((-σ*τ) * -(-(σ*B.r s)/w))
      dsimp only [c]
      field_simp
      rw [hs,Real.sq_sqrt hμ.le]
      dsimp only [k]
      ring
  have hclear (s : ℝ) (h : s ∈ Ioo 0 B.S) : Away 0 (z s) := by
    left
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs' (B.pos _ h).ne')) hw.ne'
  obtain ⟨U,hU,e,hl',hr',he'⟩ := reparam_arc B.length hcont
    (fun s h => div_pos he (hk s h)) hder
  exact ⟨U,hU,z ∘ e,by simpa [hl'] using hz₀,by simpa [hr'] using hz₁,he',
    fun s h => hclear _ ⟨hl' ▸ e.strictMono h.1,hr' ▸ e.strictMono h.2⟩⟩

end Thirteen.Classic
