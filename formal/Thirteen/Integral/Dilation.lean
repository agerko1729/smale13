module

public import Thirteen.Nest.Raise

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

theorem multiplier_dilate {f g : Polynomial ℝ} {w r s T : ℝ} {z : ℝ → Plane}
    (hw : 0 < w) (hg : ∀ u, g.eval (w*u) = w*f.eval u)
    (h : StrictHit (classicalField f) 0 r s T z) :
    deriv (returnMap (classicalField g) 0) (w*r) = deriv (returnMap (classicalField f) 0) r := by
  let P := returnMap (classicalField f) 0
  let Q := returnMap (classicalField g) 0
  have hi : StrictHit (drifting f 0) 0 r s T z := by simpa only [drifting,shifted_zero] using h
  have ht : Tendsto (fun u : ℝ => ((0:ℝ),u)) (𝓝 r) (𝓝 (0,r)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have he : (fun u => Q (w*u)) =ᶠ[𝓝 r] (fun u => w*P u) := by
    filter_upwards [ht.eventually (StrictHit.stable (drift_local f) hi).2] with u hu
    obtain ⟨_,_,hh⟩ := hu
    simp only [drifting,shifted_zero] at hh
    exact returnMap_eq (dilated_hit hw hg hh).toHit
  have hp := (analyticReturn h).differentiableAt.hasDerivAt.const_mul w
  have hq := (analyticReturn (dilated_hit hw hg h)).differentiableAt.hasDerivAt
  have hq' := hq.comp r (hasDerivAt_const_mul w)
  have e := hq'.unique (hp.congr_of_eventuallyEq he)
  exact mul_right_cancel₀ hw.ne' (e.trans (mul_comm _ _))

theorem RegularSignals.dilate {f g : Polynomial ℝ} {R : ℕ} {a b w : ℝ}
    {x : Fin (R+1) → ℝ} (h : RegularSignals f a b x) (hw : 0 < w)
    (hg : ∀ u, g.eval (w*u) = w*f.eval u) :
    RegularSignals g (w*a) (w*b) (fun i => w*x i) := by
  have H (r : ℝ) (hr : r ∈ Icc (w*a) (w*b)) :
      0 < deriv (returnMap (classicalField g) 0) r ∧
      (returnMap (classicalField g) 0 r = r → deriv (returnMap (classicalField g) 0) r ≠ 1) := by
    let y := r/w
    have hy : y ∈ Icc a b :=
      ⟨(le_div_iff₀ hw).mpr ((mul_comm _ _).trans_le hr.1),
        (div_le_iff₀ hw).mpr (hr.2.trans_eq (mul_comm _ _))⟩
    have he : r = w*y := by dsimp [y]; field_simp
    obtain ⟨s,T,z,hh⟩ := h.hits y hy
    rw [he,multiplier_dilate hw hg hh,returnMap_eq (dilated_hit hw hg hh).toHit]
    exact ⟨h.slope y hy,fun h' =>
      h.simple y hy ((returnMap_eq hh.toHit).trans (mul_left_cancel₀ hw.ne' h'))⟩
  exact ⟨h.toSignals.dilate hw hg,fun y hy => (H y hy).1,fun y hy => (H y hy).2⟩

end Thirteen.Classic
