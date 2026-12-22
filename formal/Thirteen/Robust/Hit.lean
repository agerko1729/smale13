module

public import Thirteen.Robust.Field

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- Clearing a positive clock. Adapted from Sextic.DegreeFiniteTime. -/
theorem clock_hit_image {V : Hilbert16.Field} {T x y : ℝ} {c : ℝ → ℝ} {z : ℝ → Plane}
    (hx : x < 0) (hy : y < 0) (hT : 0 < T)
    (htx : velocity V (point x) 0 ≠ 0) (hty : velocity V (point y) 0 ≠ 0)
    (h₀ : z 0 = point x) (h₁ : z T = point y)
    (hc : ContinuousOn c (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < c t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt z ((c t)⁻¹ • velocity V (z t)) t)
    (hh : ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ 0 < z t 1) :
    ∃ t f, StrictHit V 0 x y t f ∧ f '' Icc 0 t = z '' Icc 0 T := by
  obtain ⟨e,he₀,hpT,hd'⟩ := finite_clock hT
    (hc.inv₀ fun t ht => (hp t ht).ne') (fun t ht => inv_pos.mpr (hp t ht))
  have he : e.symm 0 = 0 := by simpa [he₀] using e.symm_apply_apply 0
  have hclear (t : ℝ) (ht : t ∈ Ioo 0 (e T)) :
      (z ∘ e.symm) t 0 ≠ 0 ∨ 0 < (z ∘ e.symm) t 1 :=
    hh _ ⟨by simpa [he] using e.symm.strictMono ht.1, by simpa using e.symm.strictMono ht.2⟩
  refine ⟨e T,z ∘ e.symm,⟨⟨hx,hy,htx,hpT,
    by simpa [he] using h₀,by simpa using h₁,?_,?_⟩,hty,hclear⟩,?_⟩
  · intro t ht
    have ht' : e.symm t ∈ Icc 0 T := ⟨by simpa [he] using e.symm.monotone ht.1,
      by simpa using e.symm.monotone ht.2⟩
    have he' : HasDerivAt e.symm (c (e.symm t)) t := by simpa using hd' _ ht'
    simpa only [smul_smul, mul_inv_cancel₀ (hp _ ht').ne', one_smul, Function.comp_apply]
      using (hd _ ht').scomp t he'
  · intro t ht v hv' heq
    rcases hclear t ht with hx'|hy'
    · exact hx' (congrFun heq 0)
    · rw [heq] at hy'
      exact (not_lt_of_ge hv'.le) hy'
  · rw [image_comp, e.symm.image_Icc, he, e.symm_apply_apply]

open MvPolynomial Forcing
variable {L : ℕ} (F : Forcing L)

theorem padded_hit_image {b T p : ℝ} (n : ℕ) (hT : 0 < T) (he : F.omega*T = 2*Real.pi)
    {u : ℝ → ℝ} (hb : ∀ t ∈ Icc 0 T, |u t| < b)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (F.speed t (u t) + p) t) :
    ∃ t f, StrictHit (padded F b p n) 0 (label b (u 0)) (label b (u T)) t f ∧
      f '' Icc 0 t = F.lifted b u '' Icc 0 T := by
  let z := F.lifted b u
  let c := fun t => eval (z t) (pad b n) * eval (z t) (F.clockP b)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Real.sqrt (b-u t) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (abs_lt.mp (hb t ht)).2)
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < eval (z t) (pad b n) :=
    pad_pos b n _ _ (hb t ht)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt z ((c t)⁻¹ • velocity (padded F b p n) (z t)) t := by
    dsimp only [c]
    rw [velocity_padded,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (hc t ht).ne',mul_one]
    exact perturbed_deriv F (abs_lt.mp (hb t ht)).2 (hu t ht)
  have hz : ContinuousOn z (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have h₀ : 0 ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h₁ : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have hcont : ContinuousOn c (Icc 0 T) :=
    ((pad b n).continuous_eval.comp_continuousOn hz).mul ((F.clockP b).continuous_eval.comp_continuousOn hz)
  refine clock_hit_image (neg_neg_of_pos (hp 0 h₀)) (neg_neg_of_pos (hp T h₁)) hT
    (padded_transverse F b p n _ (hb _ h₀)) (padded_transverse F b p n _ (hb _ h₁))
    (by simp [lifted, label]) (by simp [lifted, he, label]) hcont
    (fun t ht => mul_pos (hc t ht) (F.polar_clock_pos b _ _ (hp t ht))) hd ?_
  intro t ht
  exact polar_clear (hp t ⟨ht.1.le,ht.2.le⟩) ⟨mul_pos F.omega_pos ht.1,
    he ▸ mul_lt_mul_of_pos_left ht.2 F.omega_pos⟩

end Thirteen.Robust
