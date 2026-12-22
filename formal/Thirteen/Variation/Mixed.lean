module

public import Sextic.FirstVariation
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Variation
open Set Filter Topology Sextic

variable {Z : ℝ × ℝ → ℝ} {T : ℝ}

theorem slice_x (h : ContDiffAt ℝ ⊤ Z (0,T)) :
    HasDerivAt (fun u => Z (u,T)) (horizontal Z (0,T)) 0 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem slice_y (h : ContDiffAt ℝ ⊤ Z (0,T)) :
    HasDerivAt (fun t => Z (0,t)) (vertical Z (0,T)) T := by
  rw [vertical_eq (h.differentiableAt (by simp))]
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt T
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

/-- Differentiate the velocity in the initial parameter along one path. -/
theorem mixed {g : ℝ → ℝ} {v : ℝ} (h : ContDiffAt ℝ ⊤ Z (0,T))
    (he : (fun u => vertical Z (u,T)) =ᶠ[𝓝 0] g) (hv : HasDerivAt g v 0) :
    HasDerivAt (fun t => horizontal Z (0,t)) v T := by
  have H := slice_y (horizontal_smooth h)
  rw [mixed_partials h,horizontal_eq ((vertical_contDiffAt h).differentiableAt (by simp))] at H
  exact H.congr_deriv (he.deriv_eq.trans hv.deriv)

/-- The return-time derivative contributes nothing to the vertical
coordinate at a crossing of the axis. -/
theorem end_derivative {q : ℝ → ℝ} (h : ContDiffAt ℝ ⊤ Z (0,T))
    (hq : DifferentiableAt ℝ q 0) (hq' : q 0 = T) (hz : vertical Z (0,T) = 0) :
    HasDerivAt (fun u => Z (u,q u)) (horizontal Z (0,T)) 0 := by
  subst T
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have H := hd.comp_hasDerivAt 0 ((hasDerivAt_id' 0).prodMk hq.hasDerivAt)
  refine H.congr_deriv ?_
  rw [vertical_eq (h.differentiableAt (by simp))] at hz
  have eqn : ((1:ℝ),deriv q 0) = (1,0)+deriv q 0 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [eqn,map_add,map_smul,hz,smul_zero,add_zero]
  rfl

theorem nonzero_inside {X : ℝ → ℝ} {r : ℝ} (h : HasDerivAt X r 0) (hr : r ≠ 0) (ht : 0 < T) :
    ∃ t ∈ Ioo 0 T, X t ≠ 0 := by
  have H : ∀ᶠ x in 𝓝[>] (0:ℝ), X x ≠ 0 :=
    (h.eventually_ne hr).filter_mono (nhdsWithin_mono _ (by intro x hx; simpa using ne_of_gt hx))
  have good : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 T ∧ X x ≠ 0 := by
    filter_upwards [H,self_mem_nhdsWithin,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds]
      with x hx h₀ h₁
    exact ⟨⟨h₀,h₁⟩,hx⟩
  exact good.exists

end Thirteen.Classic.Variation
