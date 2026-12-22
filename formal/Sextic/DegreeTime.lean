module

public import Sextic.DegreeClearing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Clearing the denominator preserves the periodic image sets

On a periodic orbit, integration of the reciprocal speed defines a
strictly increasing clock mapping the entire real line onto itself.
The inverse clock gives a global solution with the same image.
-/

noncomputable section

namespace Sextic.Degree

open Hilbert16 Set Filter Function
open scoped Topology

/-- This formulation also applies to a rational field. For polynomial
velocities it reduces to `Hilbert16.PeriodicOrbit`. -/
def PeriodicImage (v : Plane → Plane) (C : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, (∀ t, HasDerivAt γ (v (γ t)) t) ∧ (∃ t, γ t ≠ γ 0) ∧
    (∃ T : ℝ, 0 < T ∧ Periodic γ T) ∧ range γ = C

def IsolatedImage (v : Plane → Plane) (C : Set Plane) : Prop :=
  PeriodicImage v C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicImage v D → D ⊆ U → D = C

theorem periodic_clock {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 < f t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic f T) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ 0 < e T ∧
      (∀ t, e.symm (t + e T) = e.symm t + T) ∧
      ∀ t, HasDerivAt e.symm (f (e.symm t))⁻¹ t := by
  let F := fun t : ℝ => ∫ s in (0 : ℝ)..t, f s
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMono F := strictMono_of_deriv_pos (fun t => (hd t).deriv.symm ▸ hp t)
  have h₀ : F 0 = 0 := by simp [F]
  have ht : 0 < F T := by simpa [h₀] using hm hT
  have hs : Surjective F := hc.surjective (hper.tendsto_atTop_intervalIntegral_of_pos ht hT)
    (hper.tendsto_atBot_intervalIntegral_of_pos ht hT)
  let e := hm.orderIsoOfSurjective F hs
  refine ⟨e, h₀, ht, ?_, ?_⟩
  · intro t
    apply e.injective
    rw [e.apply_symm_apply]
    have h : e (e.symm t + T) = e (e.symm t) + e T := by
      change F (e.symm t + T) = F (e.symm t) + F T
      simpa [F] using hper.intervalIntegral_add_eq_add 0 (e.symm t) hf.intervalIntegrable
    rw [h, e.apply_symm_apply]
  · intro t
    exact (hd (e.symm t)).of_local_left_inverse e.symm.continuous.continuousAt
      (hp (e.symm t)).ne' (.of_forall e.apply_symm_apply)

theorem PeriodicImage.rescale {v : Plane → Plane} {C : Set Plane} (h : PeriodicImage v C)
    {c : Plane → ℝ} (hc : Continuous c) (hp : ∀ x, 0 < c x) :
    PeriodicImage (fun x => c x • v x) C := by
  obtain ⟨γ, hd, ⟨t, ht⟩, ⟨T, hT, hper⟩, rfl⟩ := h
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hclock : Continuous (fun t => (c (γ t))⁻¹) :=
    (hc.comp hg).inv₀ fun t => (hp (γ t)).ne'
  obtain ⟨e, hz, heT, heper, he⟩ := periodic_clock hclock (fun t => inv_pos.mpr (hp (γ t)))
    hT (fun s => by rw [hper s])
  have h₀ : e.symm 0 = 0 := by simpa [hz] using e.symm_apply_apply 0
  refine ⟨γ ∘ e.symm, ?_, ⟨e t, ?_⟩, ⟨e T, heT, ?_⟩, ?_⟩
  · intro s
    simpa using (hd (e.symm s)).scomp s (he s)
  · simpa [h₀] using ht
  · intro s
    rw [comp_apply, comp_apply, heper, hper]
  · rw [range_comp, e.symm.surjective.range_eq, image_univ]

theorem periodicImage_rescale {v : Plane → Plane} {c : Plane → ℝ}
    (hc : Continuous c) (hp : ∀ x, 0 < c x) (C : Set Plane) :
    PeriodicImage (fun x => c x • v x) C ↔ PeriodicImage v C := by
  constructor
  · intro h
    have h' := h.rescale (hc.inv₀ fun x => (hp x).ne') (fun x => inv_pos.mpr (hp x))
    simpa only [Pi.inv_apply, smul_smul, inv_mul_cancel₀ (hp _).ne', one_smul] using h'
  · exact fun h => h.rescale hc hp

theorem periodicOrbit_cleared {a : Data} (h : a.regular) (C : Set Plane) :
    PeriodicOrbit (clearedField a) C ↔ PeriodicImage (rational a) C := by
  change PeriodicImage (velocity (clearedField a)) C ↔ _
  rw [funext (cleared_velocity h)]
  exact periodicImage_rescale (denominator a).continuous_eval (denominator_pos h) C

theorem limitCycle_cleared {a : Data} (h : a.regular) (C : Set Plane) :
    LimitCycle (clearedField a) C ↔ IsolatedImage (rational a) C := by
  simp only [LimitCycle, IsolatedImage, periodicOrbit_cleared h]

end Sextic.Degree
