module

public import Thirteen.Classic.Basic
public import Thirteen.Classic.Inverse
public import Thirteen.Classic.Extend
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

def halfSq (x : ℝ) := x^2/2

theorem hs_deriv (x : ℝ) : HasDerivAt halfSq x x := by
  refine (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv ?_
  ring

theorem hs_radius {T : ℝ} (h : 0 ≤ T) : halfSq (Real.sqrt (2*T)) = T := by
  rw [halfSq, Real.sq_sqrt (by positivity)]
  ring

theorem radius_hs {x : ℝ} (h : 0 ≤ x) : Real.sqrt (2 * halfSq x) = x := by
  rw [show 2 * halfSq x = x^2 by unfold halfSq; ring,Real.sqrt_sq h]

theorem hs_mono : StrictMonoOn halfSq (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold halfSq
  gcongr

/-- A regular coordinate for a branch is the sum of the horizontal distance
and the absolute vertical change. It also works at both turning points. -/
structure Branch (μ T : ℝ) (P L : ℝ → ℝ) where
  S : ℝ
  r : ℝ → ℝ
  length : 0 < S
  start : r 0 = 0
  finish : r S = Real.sqrt (2*T)
  nonneg : ∀ s ∈ Icc 0 S, 0 ≤ r s
  pos : ∀ s ∈ Ioo 0 S, 0 < r s
  ordinate : ∀ s ∈ Icc 0 S, L (halfSq (r s)) = s + L 0 - r s
  regular : ∀ s ∈ Icc 0 S, 0 < P (halfSq (r s)) - L (halfSq (r s)) + μ*r s
  tangent : ∀ s ∈ Icc 0 S, HasDerivAt r
    ((P (halfSq (r s)) - L (halfSq (r s))) /
      (P (halfSq (r s)) - L (halfSq (r s)) + μ*r s)) s

theorem branch_exists {μ T : ℝ} {P L : ℝ → ℝ} (hμ : 0 < μ) (hT : 0 < T)
    (hc : ContinuousOn P (Icc 0 T)) (hl : Lower μ T P L) : Nonempty (Branch μ T P L) := by
  let R := Real.sqrt (2*T)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have h0 : halfSq 0 = 0 := by simp [halfSq]
  have h1 : halfSq R = T := hs_radius hT.le
  have hmap : MapsTo halfSq (Icc 0 R) (Icc 0 T) := by
    intro x hx
    exact ⟨by unfold halfSq; positivity,
      (hs_mono.monotoneOn hx.1 hR.le hx.2).trans_eq h1⟩
  have hmi : MapsTo halfSq (Ioo 0 R) (Ioo 0 T) := by
    intro x hx
    exact ⟨h0 ▸ hs_mono (le_refl 0) hx.1.le hx.1,(hs_mono hx.1.le hR.le hx.2).trans_eq h1⟩
  let d := fun x => P (halfSq x) - L (halfSq x)
  let f := fun x => x + L (halfSq x) - L 0
  have hC : ContinuousOn halfSq (Icc 0 R) := fun x _ => (hs_deriv x).continuousAt.continuousWithinAt
  have hdc : ContinuousOn d (Icc 0 R) := (hc.sub hl.cont).comp hC hmap
  have hfc : ContinuousOn f (Icc 0 R) := (continuousOn_id.add (hl.cont.comp hC hmap)).sub continuousOn_const
  have hpos (x) (hx : x ∈ Ico 0 R) : 0 < d x :=
    sub_pos.mpr (hl.below _ ⟨(hmap (Ico_subset_Icc_self hx)).1,
      (hs_mono hx.1 hR.le hx.2).trans_eq h1⟩)
  have hd (x) (hx : x ∈ Icc 0 R) : 0 < d x + μ*x := by
    rcases hx.2.eq_or_lt with h|h
    · subst x
      simp only [d,h1,hl.peak,sub_self,zero_add]
      exact mul_pos hμ hR
    exact add_pos_of_pos_of_nonneg (hpos x ⟨hx.1,h⟩) (mul_nonneg hμ.le hx.1)
  have hf (x) (hx : x ∈ Ioo 0 R) : HasDerivAt f ((d x+μ*x)/d x) x := by
    have h := (hl.deriv _ (hmi hx)).comp x (hs_deriv x)
    refine (((hasDerivAt_id' x).fun_add h).sub_const (L 0)).congr_deriv ?_
    change 1+μ/d x*x = _
    have := (hpos x ⟨hx.1.le,hx.2⟩).ne'
    field_simp
  have hm : StrictMonoOn f (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc
    rw [interior_Icc]
    intro x hx
    rw [(hf x hx).deriv]
    exact div_pos (hd x (Ioo_subset_Icc_self hx)) (hpos x ⟨hx.1.le,hx.2⟩)
  have hf0 : f 0 = 0 := by simp [f,h0]
  obtain ⟨g,hg⟩ := interval_inverse hR.le hfc hm
  let S := f R
  have hS : 0 < S := hf0 ▸ hm ⟨le_rfl,hR.le⟩ ⟨hR.le,le_rfl⟩ hR
  have hg0 : g 0 = 0 := by simpa [hf0] using hg.left 0 ⟨le_rfl,hR.le⟩
  have hgR : g S = R := hg.left R ⟨hR.le,le_rfl⟩
  have hgI {s : ℝ} (hs : s ∈ Icc 0 S) : s ∈ Icc (f 0) (f R) := by rwa [hf0]
  have hgi {s : ℝ} (hs : s ∈ Ioo 0 S) : s ∈ Ioo (f 0) (f R) := by rwa [hf0]
  have hgc : ContinuousOn g (Icc 0 S) := hg.cont.mono (fun _ hs => hgI hs)
  have hgm : MapsTo g (Icc 0 S) (Icc 0 R) := fun _ hs => hg.maps (hgI hs)
  let v := fun s => d (g s) / (d (g s) + μ*g s)
  have hv : ContinuousOn v (Icc 0 S) := by
    have h := hdc.comp hgc hgm
    exact h.div (h.add (continuousOn_const.mul hgc)) (fun s hs => (hd _ (hgm hs)).ne')
  have hv' (s) (hs : s ∈ Ioo 0 S) : HasDerivAt g (v s) s := by
    have hx := hg.interior hR.le (hgi hs)
    have hn := (div_pos (hd _ (Ioo_subset_Icc_self hx)) (hpos _ ⟨hx.1.le,hx.2⟩)).ne'
    simpa only [inv_div] using hg.deriv (hgi hs) (hf _ hx) hn
  obtain ⟨z,he,hz⟩ := extend_arc hS hgc hv hv'
  refine ⟨⟨S,z,hS,(he ⟨le_rfl,hS.le⟩).trans hg0,(he ⟨hS.le,le_rfl⟩).trans hgR,?_,?_,?_,?_,?_⟩⟩
  · exact fun s hs => (he hs).symm ▸ (hgm hs).1
  · exact fun s hs => (he (Ioo_subset_Icc_self hs)).symm ▸ (hg.interior hR.le (hgi hs)).1
  · intro s hs
    rw [he hs]
    have h := hg.right s (hgI hs)
    dsimp only [f] at h
    linarith
  · intro s hs
    rw [he hs]
    exact hd _ (hgm hs)
  · intro s hs
    rw [he hs]
    exact hz s hs

end Thirteen.Classic
