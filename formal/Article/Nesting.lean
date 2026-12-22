module

public import ArticleStatement
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bounded complementary components of radial graphs

The radial coordinate divided by the graph radius is a continuous function
on the whole plane. The choice of angle need not be continuous. We descend
along the closed projection from the compact interval of angles times the
plane. Radial segments connect the strict sublevel set to the origin, and
outward rays in the strict superlevel set rule out other bounded components.
-/

noncomputable section
namespace Smale13.Article

open Set Topology

namespace RadialNesting

abbrev Turn := Icc (0 : ℝ) (2 * Real.pi)

def ray (θ t : ℝ) : Plane := ![t * Real.sin θ, -(t * Real.cos θ)]

def radius (x : Plane) : ℝ := Real.sqrt ((x 0)^2 + (x 1)^2)

lemma ray_zero (θ : ℝ) : ray θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [ray]

lemma radius_ray (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) : radius (ray θ t) = t := by
  change Real.sqrt ((t * Real.sin θ)^2 + (-(t * Real.cos θ))^2) = t
  rw [neg_sq, mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one,
    Real.sqrt_sq ht]

lemma radius_nonneg (x : Plane) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

lemma continuous_ray {X : Type*} [TopologicalSpace X] {θ t : X → ℝ}
    (hθ : Continuous θ) (ht : Continuous t) :
    Continuous (fun x => ray (θ x) (t x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ht.mul (Real.continuous_sin.comp hθ)
  · exact (ht.mul (Real.continuous_cos.comp hθ)).neg

lemma exists_angle (x : Plane) : ∃ θ : Turn, ray θ (radius x) = x := by
  let z : ℂ := ⟨-x 1, x 0⟩
  have hz : ray z.arg ‖z‖ = x := by
    ext i
    fin_cases i
    · exact z.norm_mul_sin_arg
    · change -(‖z‖ * Real.cos z.arg) = x 1
      rw [z.norm_mul_cos_arg]
      exact neg_neg _
  have hr : radius x = ‖z‖ :=
    (congrArg radius hz.symm).trans (radius_ray _ (norm_nonneg _))
  rw [hr]
  obtain ⟨hlo, hhi⟩ := z.arg_mem_Ioc
  by_cases h : 0 ≤ z.arg
  · exact ⟨⟨z.arg, h, by linarith [Real.pi_pos]⟩, hz⟩
  · have hm : z.arg + 2 * Real.pi ∈ Turn := by
      constructor <;> linarith [Real.pi_pos]
    refine ⟨⟨_, hm⟩, ?_⟩
    simpa only [ray, Real.sin_add_two_pi, Real.cos_add_two_pi] using hz

def angle (x : Plane) : Turn := (exists_angle x).choose

lemma ray_angle (x : Plane) : ray (angle x) (radius x) = x :=
  (exists_angle x).choose_spec

structure Profile where
  r : ℝ → ℝ
  cont : ContinuousOn r Turn
  seam : r 0 = r (2 * Real.pi)
  pos : ∀ θ ∈ Turn, 0 < r θ

namespace Profile

variable (p : Profile)

def curve : Set Plane := (fun θ => ray θ (p.r θ)) '' Turn

lemma radius_agrees {θ φ t : ℝ} (hθ : θ ∈ Turn) (hφ : φ ∈ Turn)
    (ht : 0 < t) (h : ray θ t = ray φ t) : p.r θ = p.r φ := by
  have hs : Real.sin θ = Real.sin φ :=
    mul_left_cancel₀ ht.ne' (congrFun h 0)
  have hc : Real.cos θ = Real.cos φ :=
    mul_left_cancel₀ ht.ne' (neg_inj.mp (congrFun h 1))
  have he : Real.cos (θ - φ) = 1 := by
    rw [Real.cos_sub, hs, hc]
    nlinarith only [Real.sin_sq_add_cos_sq φ]
  by_cases hlo : -(2 * Real.pi) < θ - φ
  · by_cases hhi : θ - φ < 2 * Real.pi
    · have heq := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp he
      rw [sub_eq_zero.mp heq]
    · have h₁ : θ = 2 * Real.pi := by linarith [hθ.2, hφ.1]
      have h₂ : φ = 0 := by linarith [hθ.2, hφ.1]
      rw [h₁, h₂, p.seam]
  · have h₁ : θ = 0 := by linarith [hθ.1, hφ.2]
    have h₂ : φ = 2 * Real.pi := by linarith [hθ.1, hφ.2]
    rw [h₁, h₂, p.seam]

def gauge (x : Plane) : ℝ := radius x / p.r (angle x)

lemma gauge_ray {θ t : ℝ} (hθ : θ ∈ Turn) (ht : 0 ≤ t) :
    p.gauge (ray θ t) = t / p.r θ := by
  rw [gauge, radius_ray θ ht]
  rcases ht.eq_or_lt with h0 | hpos
  · simp only [← h0, zero_div]
  · have h := ray_angle (ray θ t)
    rw [radius_ray θ ht] at h
    rw [p.radius_agrees (angle _).property hθ hpos h]

lemma gauge_zero : p.gauge 0 = 0 := by simp [gauge, radius]

lemma continuous_gauge : Continuous p.gauge := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  -- Over x retain precisely the angles that represent x. The quotient is
  -- constant over this fiber, including when x is the origin.
  let A : Set (Turn × Plane) := {u | ray u.1 (radius u.2) = u.2}
  let f : Turn × Plane → ℝ := fun u => radius u.2 / p.r u.1
  have hA : IsClosed A :=
    isClosed_eq (continuous_ray (continuous_subtype_val.comp continuous_fst)
      (continuous_radius.comp continuous_snd)) continuous_snd
  have hf : Continuous f :=
    (continuous_radius.comp continuous_snd).div (p.cont.domRestrict.comp continuous_fst)
      (fun u => (p.pos _ u.1.property).ne')
  have heq : p.gauge ⁻¹' S = Prod.snd '' (A ∩ f ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      exact ⟨(angle x, x), ⟨ray_angle x, hx⟩, rfl⟩
    · rintro ⟨⟨θ, y⟩, ⟨hy, hval⟩, rfl⟩
      change p.gauge y ∈ S
      change ray θ (radius y) = y at hy
      have hid := p.gauge_ray θ.property (radius_nonneg y)
      rw [hy] at hid
      rw [hid]
      exact hval
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (hA.inter (hS.preimage hf))

lemma mem_curve {x : Plane} : x ∈ p.curve ↔ p.gauge x = 1 := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [p.gauge_ray hθ (p.pos _ hθ).le, div_self (p.pos _ hθ).ne']
  · intro hx
    have ht : radius x = p.r (angle x) :=
      (div_eq_one_iff_eq (p.pos _ (angle x).property).ne').mp hx
    refine ⟨angle x, (angle x).property, ?_⟩
    change ray (angle x) (p.r (angle x)) = x
    rw [← ht, ray_angle]

lemma gauge_lt_one {x : Plane} :
    p.gauge x < 1 ↔ radius x < p.r (angle x) :=
  div_lt_one (p.pos _ (angle x).property)

lemma bounded_sublevel : Bornology.IsBounded {x | p.gauge x < 1} := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image p.cont
  let f : ℝ × ℝ → Plane := fun u => ray u.1 u.2
  have hf : Continuous f := continuous_ray continuous_fst continuous_snd
  have hK : IsCompact (f '' (Turn ×ˢ Icc 0 B)) :=
    (isCompact_Icc.prod isCompact_Icc).image hf
  apply hK.isBounded.subset
  intro x hx
  have hb : p.r (angle x) ≤ B := hB ⟨angle x, (angle x).property, rfl⟩
  refine ⟨(angle x, radius x), ⟨(angle x).property, radius_nonneg x, ?_⟩, ray_angle x⟩
  exact (p.gauge_lt_one.mp hx).le.trans hb

lemma zero_not_mem : (0 : Plane) ∉ p.curve := by
  rw [p.mem_curve, p.gauge_zero]
  exact zero_ne_one

lemma component_zero :
    connectedComponentIn p.curveᶜ 0 = {x | p.gauge x < 1} := by
  ext x
  constructor
  · intro hx
    change p.gauge x < 1
    by_contra! h
    have h0 : (0 : Plane) ∈ connectedComponentIn p.curveᶜ 0 :=
      mem_connectedComponentIn p.zero_not_mem
    have hbetween : 1 ∈ Icc (p.gauge 0) (p.gauge x) :=
      ⟨by rw [p.gauge_zero]; exact zero_le_one, h⟩
    obtain ⟨y, hy, he⟩ := isPreconnected_connectedComponentIn.intermediate_value
      h0 hx p.continuous_gauge.continuousOn hbetween
    exact connectedComponentIn_subset _ _ hy (p.mem_curve.mpr he)
  · intro hx
    let θ := angle x
    let S := ray θ '' Icc 0 (radius x)
    have hc : Continuous (ray θ) := continuous_ray continuous_const continuous_id
    have hs : IsPreconnected S := isPreconnected_Icc.image _ hc.continuousOn
    have h0 : (0 : Plane) ∈ S :=
      ⟨0, ⟨le_rfl, radius_nonneg _⟩, ray_zero _⟩
    have hsub : S ⊆ p.curveᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      have hval : p.gauge (ray θ t) < 1 := by
        rw [p.gauge_ray θ.property ht.1, div_lt_one (p.pos _ θ.property)]
        exact ht.2.trans_lt (p.gauge_lt_one.mp hx)
      exact hval.ne (p.mem_curve.mp hmem)
    exact hs.subset_connectedComponentIn h0 hsub
      ⟨radius x, ⟨radius_nonneg _, le_rfl⟩, ray_angle _⟩

lemma unbounded_component {x : Plane} (hx : 1 < p.gauge x) :
    ¬ Bornology.IsBounded (connectedComponentIn p.curveᶜ x) := by
  let θ := angle x
  have hlt : p.r θ < radius x := (one_lt_div (p.pos _ θ.property)).mp hx
  let S := ray θ '' Ici (radius x)
  have hc : Continuous (ray θ) := continuous_ray continuous_const continuous_id
  have hs : IsPreconnected S := isPreconnected_Ici.image _ hc.continuousOn
  have hxs : x ∈ S := ⟨radius x, le_rfl, ray_angle _⟩
  have hsub : S ⊆ p.curveᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hval : 1 < p.gauge (ray θ t) := by
      rw [p.gauge_ray θ.property ((radius_nonneg x).trans ht),
        one_lt_div (p.pos _ θ.property)]
      exact hlt.trans_le ht
    exact hval.ne' (p.mem_curve.mp hmem)
  intro hbound
  obtain ⟨B, hB⟩ := hbound.isCompact_closure.bddAbove_image continuous_radius.continuousOn
  let t := max (radius x) (B + 1)
  have ht : radius x ≤ t := le_max_left _ _
  have hy : ray θ t ∈ connectedComponentIn p.curveᶜ x :=
    hs.subset_connectedComponentIn hxs hsub ⟨t, ht, rfl⟩
  have hle : radius (ray θ t) ≤ B := hB ⟨_, subset_closure hy, rfl⟩
  rw [radius_ray _ ((radius_nonneg x).trans ht)] at hle
  exact (lt_of_lt_of_le (lt_add_one B) (le_max_right _ _)).not_ge hle

lemma inside_eq : Inside p.curve = {x | p.gauge x < 1} := by
  ext x
  constructor
  · rintro ⟨hnot, hb⟩
    have hne : p.gauge x ≠ 1 := fun h => hnot (p.mem_curve.mpr h)
    exact lt_of_le_of_ne (le_of_not_gt (fun h => p.unbounded_component h hb)) hne
  · intro hx
    have hcomp : x ∈ connectedComponentIn p.curveᶜ 0 := by
      rw [p.component_zero]
      exact hx
    refine ⟨connectedComponentIn_subset _ _ hcomp, ?_⟩
    rw [← connectedComponentIn_eq hcomp, p.component_zero]
    exact p.bounded_sublevel

lemma nested (q : Profile) (h : ∀ θ ∈ Turn, q.r θ < p.r θ) :
    q.curve ∪ Inside q.curve ⊆ Inside p.curve := by
  rw [q.inside_eq, p.inside_eq]
  intro x hx
  have hle : q.gauge x ≤ 1 := by
    rcases hx with hx | hx
    · exact (q.mem_curve.mp hx).le
    · exact le_of_lt hx
  have hr : radius x ≤ q.r (angle x) :=
    (div_le_one (q.pos _ (angle x).property)).mp hle
  exact p.gauge_lt_one.mpr (hr.trans_lt (h _ (angle x).property))

end Profile
end RadialNesting

open RadialNesting

/-- A strictly ordered family of positive radial graphs has nested bounded
complementary components. The origin belongs to the unique such component
of each graph. -/
public theorem radial_enclosed {N : ℕ} {C : Fin N → Set Plane} (h : Radial C) :
    Enclosed C := by
  obtain ⟨r, hr, hanti⟩ := h
  let p : Fin N → Profile := fun i => ⟨r i, (hr i).1, (hr i).2.1, (hr i).2.2.1⟩
  have hC (i : Fin N) : C i = (p i).curve := (hr i).2.2.2
  constructor
  · intro i
    rw [hC i, (p i).component_zero, (p i).inside_eq]
    exact ⟨by simp [(p i).gauge_zero], rfl⟩
  · intro i j hij
    rw [hC i, hC j]
    exact (p i).nested (p j) (fun θ hθ => hanti θ hθ hij)

#print axioms radial_enclosed

end Smale13.Article
