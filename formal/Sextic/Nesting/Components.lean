module

public import Sextic.Nesting.Normal
public import Sextic.Nesting.Ray

@[expose] public section

/-!
There are at most two components of the complement of a periodic orbit.
A segment to a Euclidean nearest point (with that point deleted) misses
the orbit. It is normal to the velocity and reaches one of the
two preconnected short offsets, extending it if necessary.
-/

open Hilbert16 Set Filter Topology
noncomputable section
namespace Sextic.Nesting

variable {V : Field} {C : Set Plane}

private lemma sq_smul (z : Plane) (t : ℝ) :
    Crossing.sq (t • z) = t ^ 2 * Crossing.sq z := by
  simp only [Crossing.sq,Crossing.dot,Pi.smul_apply,smul_eq_mul]
  ring

private lemma perp_span {v z : Plane} (hv : v ≠ 0) (hz : Crossing.dot v z = 0) :
    ∃ s : ℝ, z = s • perp v := by
  unfold Crossing.dot at hz
  by_cases hx : v 0 = 0
  · have hy : v 1 ≠ 0 := by
      intro he
      apply hv
      funext i
      fin_cases i <;> simp [hx,he]
    have h : z 1 = 0 := by simpa [hx,hy] using hz
    refine ⟨-z 0 / v 1, ?_⟩
    funext i
    fin_cases i <;> simp [perp,h,hx,hy]
  · refine ⟨z 1 / v 0, ?_⟩
    funext i
    fin_cases i <;> simp [perp,hx]
    field_simp
    linarith only [hz]

private lemma nearest_segment (hc : PeriodicOrbit V C) {x v : Plane} {s : ℝ}
    (hx : x ∉ C) (he : x = Crossing.near hc x + s • v) {t : ℝ}
    (ht : t ∈ Ioc 0 s) : Crossing.near hc x + t • v ∉ C := by
  intro hit
  have h := Crossing.near_le hc x hit
  have hv : v ≠ 0 := by
    intro hv
    have hh : x = Crossing.near hc x := by simpa [hv] using he
    exact hx (hh.symm ▸ Crossing.near_mem hc x)
  have hd : x - Crossing.near hc x = s • v := sub_eq_iff_eq_add'.mpr he
  rw [sub_add_eq_sub_sub,hd,← sub_smul,sq_smul,sq_smul] at h
  have hl : (s-t)^2 < s^2 := by nlinarith [ht.1,ht.2]
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hl (Crossing.sq_pos hv))) h

private lemma offset_component (hc : PeriodicOrbit V C) {δ : ℝ} (hδ : 0 < δ)
    (hoff : ∀ p ∈ C, ∀ s : ℝ, |s| ≤ δ → s ≠ 0 → p + s • perp (velocity V p) ∉ C)
    {x p₀ : Plane} (hx : x ∉ C) (hp₀ : p₀ ∈ C)
    {k s : ℝ} (hk : |k| = 1) (hs : 0 < s)
    (he : x = Crossing.near hc x + s • (k • perp (velocity V (Crossing.near hc x)))) :
    connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ (p₀ + (δ*k) • perp (velocity V p₀)) := by
  let p := Crossing.near hc x
  have hp : p ∈ C := Crossing.near_mem hc x
  let line := fun t : ℝ => p + (t*k) • perp (velocity V p)
  let off := fun q => q + (δ*k) • perp (velocity V q)
  have he' : x = line s := by simpa [line,mul_smul] using he
  have hc' : Continuous line := by unfold line; fun_prop
  have hcomp : connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ (off p) := by
    let L := line '' Ioc 0 (max s δ)
    have hL : L ⊆ Cᶜ := by
      rintro _ ⟨t,ht,rfl⟩
      rcases le_max_iff.mp ht.2 with ht'|ht'
      · change line t ∉ C
        simpa [line,mul_smul] using nearest_segment hc hx he ⟨ht.1,ht'⟩
      · exact hoff p hp (t*k) (by simpa [abs_mul,hk,abs_of_pos ht.1])
          (mul_ne_zero ht.1.ne' (abs_ne_zero.mp (hk.trans_ne one_ne_zero)))
    apply connectedComponentIn_eq
    have hpc : IsPreconnected L := isPreconnected_Ioc.image line hc'.continuousOn
    exact hpc.subset_connectedComponentIn ⟨s,⟨hs,le_max_left _ _⟩,he'.symm⟩ hL
      ⟨δ,⟨hδ,le_max_right _ _⟩,rfl⟩
  rw [hcomp]
  apply connectedComponentIn_eq
  have hs' : off '' C ⊆ Cᶜ := by
    rintro _ ⟨q,hq,rfl⟩
    exact hoff q hq (δ*k) (by simp [abs_mul,hk,abs_of_pos hδ])
      (mul_ne_zero hδ.ne' (abs_ne_zero.mp (hk.trans_ne one_ne_zero)))
  exact ((preconnected hc).image off (offset_continuous V (δ*k)).continuousOn).subset_connectedComponentIn
    ⟨p,hp,rfl⟩ hs' ⟨p₀,hp₀,rfl⟩

theorem two_components (hc : PeriodicOrbit V C) :
    ∃ A B : Set Plane, ∀ x ∉ C,
      connectedComponentIn Cᶜ x = A ∨ connectedComponentIn Cᶜ x = B := by
  obtain ⟨p₀,hp₀⟩ := hc.nonempty
  obtain ⟨δ,hδ,hδ'⟩ := short_offset hc
  let comp := fun k : ℝ => connectedComponentIn Cᶜ (p₀ + (δ*k) • perp (velocity V p₀))
  refine ⟨comp 1,comp (-1),fun x hx => ?_⟩
  have hp := Crossing.near_mem hc x
  obtain ⟨s,h⟩ := perp_span (hc.velocity_ne_zero hp) (Crossing.normal hc x)
  have he := sub_eq_iff_eq_add'.mp h
  rcases lt_trichotomy 0 s with hpos|heq|hneg
  · left
    exact offset_component hc hδ hδ' hx hp₀ (k := 1) (by norm_num) hpos (by simpa using he)
  · have ha : x = Crossing.near hc x := by simpa [← heq] using he
    exact (hx (ha.symm ▸ hp)).elim
  · right
    exact offset_component hc hδ hδ' hx hp₀ (k := -1) (by norm_num)
      (neg_pos.mpr hneg) (by simpa using he)

end Sextic.Nesting
