module

public import Sextic.Nesting.Components

@[expose] public section

/-!
# The bounded complementary component and nesting on a common ray

The bounded and unbounded components are distinguished by the two
sides of a unique transverse crossing. This proves strict nesting
in terms of connected components of the actual planar complements.
-/

open Hilbert16 Set Filter Topology
noncomputable section
namespace Sextic
open Nesting

variable {V : Field} {C D : Set Plane} {r s cut : ℝ}

private lemma inside_union {x : Plane} (hx : x ∈ interiorOf C) :
    connectedComponentIn Cᶜ x ⊆ interiorOf C := by
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy) ▸ hx.2⟩

/-- For any interior point, its connected component in the complement
is exactly the union of all bounded complementary components. -/
theorem inside_eq (hc : PeriodicOrbit V C) (hr : C ∩ (point '' Iio cut) = {point r})
    {x : Plane} (hx : x ∈ interiorOf C) :
    connectedComponentIn Cᶜ x = interiorOf C := by
  refine Subset.antisymm (inside_union hx) ?_
  intro y hy
  obtain ⟨A,B,h⟩ := two_components hc
  obtain ⟨hu,hb⟩ := ray_outside hr (show r-1 < r by linarith)
  have hxy : connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ y := by
    have xx := hx.2
    have yy := hy.2
    rcases h _ hu with ha|ha
    · rw [ha] at hb
      have ex := (h _ hx.1).resolve_left (fun e => hb (e ▸ xx))
      have ey := (h _ hy.1).resolve_left (fun e => hb (e ▸ yy))
      exact ex.trans ey.symm
    · rw [ha] at hb
      have ex := (h _ hx.1).resolve_right (fun e => hb (e ▸ xx))
      have ey := (h _ hy.1).resolve_right (fun e => hb (e ▸ yy))
      exact ex.trans ey.symm
  rw [hxy]
  exact mem_connectedComponentIn hy.1

theorem nested_pair (hc : PeriodicOrbit V C) (hd : PeriodicOrbit V D) (hne : C ≠ D)
    (hr : C ∩ (point '' Iio cut) = {point r}) (hs : D ∩ (point '' Iio cut) = {point s})
    (hcr : velocity V (point r) 0 ≠ 0) (hds : velocity V (point s) 0 ≠ 0) (hrs : r < s) :
    D ∪ interiorOf D ⊆ interiorOf C := by
  have hdis := hc.disjoint_of_ne hd hne
  have hCd : C ⊆ Dᶜ := Set.disjoint_left.mp hdis
  have hDc : D ⊆ Cᶜ := Set.disjoint_left.mp hdis.symm
  have hx := ray_inside hc hr hcr hrs (hit_data hs).2
  have hin : D ⊆ interiorOf C :=
    ((preconnected hd).subset_connectedComponentIn (hit_data hs).1 hDc).trans (inside_union hx)
  have hout : interiorOf D ⊆ Cᶜ := by
    intro y hy hyc
    have hb := (preconnected hc).subset_connectedComponentIn hyc hCd (hit_data hr).1
    exact (ray_outside hs hrs).2 (inside_union hy hb).2
  obtain ⟨t,hst,ht⟩ := exists_between (hit_data hs).2
  have hd' := ray_inside hd hs hds hst ht
  have hc' := ray_inside hc hr hcr (hrs.trans hst) ht
  have he := inside_eq hd hs hd'
  have hi : IsPreconnected (interiorOf D) := he ▸ isPreconnected_connectedComponentIn
  exact union_subset hin ((hi.subset_connectedComponentIn hd' hout).trans (inside_union hc'))

/-- All cycles surround one point. Their unique bounded complementary
components are strictly nested, with the more negative ordinate
corresponding to the outer orbit. -/
theorem nesting {k : ℕ} {C : Fin k → Set Plane} {r : Fin k → ℝ}
    (hinj : Function.Injective C) (hper : ∀ i, PeriodicOrbit V (C i))
    (hr : ∀ i, C i ∩ (point '' Iio cut) = {point (r i)})
    (htr : ∀ i, velocity V (point (r i)) 0 ≠ 0) :
    (∃ x : Plane, ∀ i, x ∈ interiorOf (C i) ∧ connectedComponentIn (C i)ᶜ x = interiorOf (C i)) ∧
    (∀ i j, r i < r j → C j ∪ interiorOf (C j) ⊆ interiorOf (C i)) := by
  have h : ∀ᶠ s in 𝓝 cut, ∀ i, r i < s :=
    eventually_all.mpr fun i => lt_mem_nhds (hit_data (hr i)).2
  obtain ⟨s, hs, ht⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s:=Iio cut))).and self_mem_nhdsWithin).exists
  refine ⟨⟨point s,fun i => ?_⟩,fun i j hij => ?_⟩
  · have hi := ray_inside (hper i) (hr i) (htr i) (hs i) ht
    exact ⟨hi,inside_eq (hper i) (hr i) hi⟩
  · have hne : C i ≠ C j := fun he => hij.ne (congrArg r (hinj he))
    exact nested_pair (hper i) (hper j) hne (hr i) (hr j) (htr i) (htr j) hij

end Sextic
