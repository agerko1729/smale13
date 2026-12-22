module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, Hilbert16/Rotation/Implicit.lean. -/

/-! An implicit equation with a scalar unknown and an analytic parameter family. -/

open Filter
open scoped Topology

namespace Hilbert16.Rotation

/-- Local analytic graph of the zeros, with uniqueness on a full
neighborhood of the base point in the product space. -/
theorem implicit_graph {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} {p : P} {x : ℝ}
    (han : AnalyticAt ℝ f (p, x)) (hfix : f (p, x) = 0)
    (hn : fderiv ℝ f (p, x) (0, 1) ≠ 0) :
    ∃ ψ : P → ℝ, AnalyticAt ℝ ψ p ∧ ψ p = x ∧
      (∀ᶠ q in 𝓝 p, f (q, ψ q) = 0) ∧
      ∀ᶠ z in 𝓝 (p, x), f z = 0 ↔ z.2 = ψ z.1 := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  let F := fun z : P × ℝ => (z.1, f z)
  let L := (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f (p, x))
  have hL : Function.Injective L := by
    rintro ⟨q, y⟩ ⟨u, v⟩ h
    have hq : q = u := congrArg Prod.fst h
    subst u
    have hy : fderiv ℝ f (p, x) (q, y) = fderiv ℝ f (p, x) (q, v) :=
      congrArg Prod.snd h
    have hs : (q, y) - (q, v) = (y - v) • ((0, 1) : P × ℝ) := by ext <;> simp
    rw [← sub_eq_zero, ← map_sub, hs, map_smul, smul_eq_mul] at hy
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hn)]
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have hE : (E : (P × ℝ) →L[ℝ] (P × ℝ)) = L := rfl
  have hF : HasStrictFDerivAt F (E : (P × ℝ) →L[ℝ] (P × ℝ)) (p, x) := by
    rw [hE]
    exact hasStrictFDerivAt_fst.prodMk han.hasStrictFDerivAt
  have hF0 : F (p, x) = (p, 0) := by simp only [F, hfix]
  let G := hF.localInverse F E (p, x)
  have hG : AnalyticAt ℝ G (p, 0) := by
    rw [← hF0]
    exact (hF.toOpenPartialHomeomorph F).analyticAt_symm' hF.mem_toOpenPartialHomeomorph_source
      (analyticAt_fst.prod han) hF.hasFDerivAt.fderiv
  have hG0 : G (p, 0) = (p, x) := by
    simpa only [hF0] using hF.localInverse_apply_image
  let ψ := fun q : P => (G (q, 0)).2
  have hline : AnalyticAt ℝ (fun q : P => (q, (0 : ℝ))) p :=
    analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℝ ψ p := analyticAt_snd.comp (hG.comp_of_eq hline rfl)
  have hr : ∀ᶠ z in 𝓝 ((p, 0) : P × ℝ), F (G z) = z := by
    simpa only [hF0] using hF.eventually_right_inverse
  have hroot : ∀ᶠ q in 𝓝 p, f (q, ψ q) = 0 := by
    filter_upwards [hline.continuousAt.eventually hr] with q h
    have hx : (G (q, 0)).1 = q := congrArg Prod.fst h
    have hy : f (G (q, 0)) = 0 := congrArg Prod.snd h
    have : (q, ψ q) = G (q, 0) := Prod.ext hx.symm rfl
    rwa [this]
  refine ⟨ψ, hψ, congrArg Prod.snd hG0, hroot, ?_⟩
  have hl : ∀ᶠ z in 𝓝 (p, x), G (F z) = z := hF.eventually_left_inverse
  filter_upwards [hl, continuousAt_fst.eventually hroot] with z hz h
  constructor
  · intro hzero
    change G (z.1, f z) = z at hz
    rw [hzero] at hz
    exact congrArg Prod.snd hz.symm
  · intro heq
    rw [← heq] at h
    exact h

end Hilbert16.Rotation
