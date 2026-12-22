module

public import Sextic.Nesting.Side
public import Sextic.Crossing

@[expose] public section

/-!
If a periodic orbit meets a downward vertical ray exactly once, the
part of the ray below the hit is in an unbounded component. At a
transverse hit the defining equation changes sign, so the part above
it is in a bounded component.
-/

open Hilbert16 Set Filter Topology
noncomputable section
namespace Sextic

/-- Union of the bounded connected components of the complement.
For the periodic images below it is itself a single component. -/
def interiorOf (C : Set Plane) : Set Plane :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

namespace Nesting

variable {V : Field} {C : Set Plane} {cut r s : ℝ}

lemma preconnected (hc : PeriodicOrbit V C) : IsPreconnected C := by
  obtain ⟨γ,hγ,_,_,rfl⟩ := hc
  exact (isConnected_range (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)).isPreconnected

lemma negative_inside (L : Level V C) {x : Plane} (hx : L.g x < 0) : x ∈ interiorOf C := by
  have hh : x ∈ Cᶜ := fun hu => ne_of_lt hx ((L.root _).mpr hu)
  refine ⟨hh, L.bounded.subset ?_⟩
  intro y hy
  change L.g y ≤ 0
  by_contra! he
  obtain ⟨z,hz,hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hh) hy L.cont.continuousOn ⟨hx.le,he.le⟩
  exact connectedComponentIn_subset _ _ hz ((L.root _).mp hz0)

lemma hit_data (hr : C ∩ (point '' Iio cut) = {point r}) : point r ∈ C ∧ r < cut := by
  have h : point r ∈ C ∩ (point '' Iio cut) := hr.symm ▸ mem_singleton _
  obtain ⟨u,hu,he⟩ := h.2
  exact ⟨h.1, injective_point he ▸ hu⟩

lemma only_hit (hr : C ∩ (point '' Iio cut) = {point r})
    (h : s < cut) (hC : point s ∈ C) : s = r := by
  exact injective_point (hr.le ⟨hC,⟨s,h,rfl⟩⟩)

lemma lower_unbounded (s : ℝ) : ¬ Bornology.IsBounded (point '' Iic s) := by
  intro h
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp h
  let t := min s (-R-1)
  have he := Metric.mem_closedBall.mp (hR (mem_image_of_mem point (show t ∈ Iic s from mem_Iic.mpr (min_le_left _ _))))
  rw [dist_zero_right] at he
  have ht : |t| ≤ R := (norm_le_pi_norm (point t) 1).trans he
  have hn : t ≤ -R-1 := min_le_right _ _
  linarith [neg_le_abs t]

lemma cross_deriv (L : Level V C) (h : point r ∈ C) :
    HasDerivAt (L.g ∘ point) (L.k * velocity V (point r) 0) r := by
  have hp : HasDerivAt point (point 1) r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const r 0
    · exact hasDerivAt_id r
  have hd := (L.an _ h).differentiableAt.hasFDerivAt.comp_hasDerivAt r hp
  rw [L.oriented _ h] at hd
  simpa [det₂,point] using hd

end Nesting

open Nesting

variable {V : Field} {C : Set Plane} {cut r s : ℝ}

theorem ray_outside (hr : C ∩ (point '' Iio cut) = {point r}) (hs : s < r) :
    point s ∉ C ∧ ¬ Bornology.IsBounded (connectedComponentIn Cᶜ (point s)) := by
  have hh : point '' Iic s ⊆ Cᶜ := by
    rintro _ ⟨u,hu,rfl⟩ hy
    have h : u < r := lt_of_le_of_lt hu hs
    exact h.ne (only_hit hr (h.trans (hit_data hr).2) hy)
  have hs' : point s ∈ point '' Iic s := ⟨s,mem_Iic.mpr le_rfl,rfl⟩
  refine ⟨hh hs', fun hb => lower_unbounded s (hb.subset ?_)⟩
  exact (isPreconnected_Iic.image _ continuous_point.continuousOn).subset_connectedComponentIn hs' hh

theorem ray_inside (hc : PeriodicOrbit V C) (hr : C ∩ (point '' Iio cut) = {point r})
    (htr : velocity V (point r) 0 ≠ 0) (hs : r < s) (hs' : s < cut) :
    point s ∈ interiorOf C := by
  obtain ⟨L⟩ := level_exists hc
  apply negative_inside L
  by_contra! he
  let f := L.g ∘ point
  have hf : Continuous f := L.cont.comp continuous_point
  have h0 : f r = 0 := (L.root _).mpr (hit_data hr).1
  have hmin : IsLocalMin f r := by
    filter_upwards [gt_mem_nhds hs] with u hu
    rw [h0]
    by_contra! neg
    rcases lt_trichotomy u r with lt | eq | gt
    · exact (ray_outside hr lt).2 (negative_inside L neg).2
    · simp [eq,h0] at neg
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hu.le hf.continuousOn ⟨neg.le,he⟩
      exact (gt.trans_le hz.1).ne' (only_hit hr (hz.2.trans_lt hs') ((L.root _).mp hz0))
  exact mul_ne_zero L.kne htr (hmin.hasDerivAt_eq_zero (cross_deriv L (hit_data hr).1))

end Sextic
