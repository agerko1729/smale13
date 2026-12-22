module

public import Thirteen.Nest.Perturb
public import Thirteen.Robust.Sard

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- On a compact strip, positivity of the parameter derivative permits
a choice of parameter for which every fixed point is nondegenerate. -/
theorem simple_fixed_strip {P : ℝ → ℝ → ℝ} {a b e : ℝ} (hab : a ≤ b) (he : 0 < e)
    (hs : ∀ p ∈ Icc 0 e, ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ (Function.uncurry P) (p,x))
    (hd : ∀ p ∈ Icc 0 e, ∀ x ∈ Icc a b, 0 < deriv (fun w => P w x) p) :
    ∃ p ∈ Ioo 0 e, ∀ x ∈ Icc a b, P p x = x → deriv (P p) x ≠ 1 := by
  let A := (Icc 0 e) ×ˢ (Icc a b)
  let H := fun z => fderiv ℝ (Function.uncurry P) z (1,0)
  have hH {p x : ℝ} (hp : p ∈ Icc 0 e) (hx : x ∈ Icc a b) :
      HasDerivAt (fun w => P w x) (H (p,x)) p := by
    have h : HasDerivAt (fun w : ℝ => (w,x)) (1,0) p :=
      (hasDerivAt_id' p).prodMk (hasDerivAt_const p x)
    have hh := ((hs p hp x hx).differentiableAt (by simp)).hasFDerivAt
    exact hh.comp_hasDerivAt p h
  have hcont : ContinuousOn H A := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have h : ContDiffAt ℝ ⊤ (fderiv ℝ (Function.uncurry P)) (p,x) :=
      (hs p hp x hx).fderiv_right (by simp)
    exact (h.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have ha : A.Nonempty := ⟨(0,a),⟨le_rfl,he.le⟩,⟨le_rfl,hab⟩⟩
  obtain ⟨⟨q,y⟩,⟨hq,hy⟩,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ha hcont
  let K := H (q,y)
  have hK : 0 < K := by
    unfold K
    rw [← (hH hq hy).deriv]
    exact hd q hq y hy
  let D := fun p x => P p x - x
  have hsep : ∀ p ∈ Ioo 0 e, ∀ r ∈ Ioo 0 e, ∀ x ∈ Icc a b,
      K * |p-r| ≤ |D p x - D r x| := by
    intro p hp r hr x hx
    let g := fun u => P u x - K*u
    have hg (u : ℝ) (hu : u ∈ Icc 0 e) : HasDerivAt g (H (u,x) - K) u :=
      (hH hu hx).sub (hasDerivAt_const_mul K)
    have hm : MonotoneOn g (Icc 0 e) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      intro u hu
      rw [(hg u (interior_subset hu)).deriv]
      exact sub_nonneg.mpr (hmin (show (u,x) ∈ A from ⟨interior_subset hu,hx⟩))
    have hle {p r : ℝ} (hp : p ∈ Ioo 0 e) (hr : r ∈ Ioo 0 e) (h : r ≤ p) :
        K * |p-r| ≤ |D p x - D r x| := by
      have h' := hm (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hp) h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      refine le_trans ?_ (le_abs_self _)
      dsimp only [g,D] at *
      linarith
    rcases le_total p r with h | h
    · rw [abs_sub_comm p,abs_sub_comm (D p x)]
      exact hle hr hp h
    · exact hle hp hr h
  obtain ⟨p,hp,hfix⟩ := Robust.regular_parameter he hK hsep
  refine ⟨p,hp,fun x hx heq h' => ?_⟩
  apply hfix x hx (sub_eq_zero.mpr heq)
  have hPx : DifferentiableAt ℝ (P p) x :=
    ((hs p (Ioo_subset_Icc_self hp) x hx).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hj := hPx.hasDerivAt.sub (hasDerivAt_id' x)
  rw [h',sub_self] at hj
  exact hj

end Thirteen.Classic
