module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Tactic.Abel

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/LocalFlow/Implicit.lean. -/

/-! # Analytic solution of a Banach-space equation at a vanishing parameter -/

namespace Hilbert16.LocalFlow

open Filter
open scoped Topology

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Near a zero of the scalar parameter `t`, the equation
`q = u(b) + t(b) • H(b,q)` has a unique nearby analytic solution.
Subtracting the central value of `H` makes the derivative in the
inverse function theorem the identity on the product Banach space. -/
theorem analytic_fixed_point {a : A} {t : A → ℝ} {u : A → Y} {H : A × Y → Y}
    (ht : AnalyticAt ℝ t a) (hzero : t a = 0) (hu : AnalyticAt ℝ u a)
    (hH : AnalyticAt ℝ H (a, u a)) :
    ∃ Q : A → Y, AnalyticAt ℝ Q a ∧ Q a = u a ∧
      (∀ᶠ b in 𝓝 a, Q b = u b + t b • H (b, Q b)) ∧
      ∀ᶠ z in 𝓝 (a, u a), z.2 = u z.1 + t z.1 • H z → z.2 = Q z.1 := by
  let z₀ := (a, u a)
  let f := fun z : A × Y => t z.1
  let g := fun z : A × Y => H z - H z₀
  have hf : AnalyticAt ℝ f z₀ := ht.comp analyticAt_fst
  have hg : AnalyticAt ℝ g z₀ := hH.fun_sub analyticAt_const
  have hd : HasStrictFDerivAt (fun z => f z • g z) (0 : A × Y →L[ℝ] Y) z₀ := by
    have h := hf.hasStrictFDerivAt.smul hg.hasStrictFDerivAt
    have hf₀ : f z₀ = 0 := hzero
    have hg₀ : g z₀ = 0 := sub_self _
    have hmap : f z₀ • fderiv ℝ g z₀ + (fderiv ℝ f z₀).smulRight (g z₀) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      simp [hf₀, hg₀]
    rwa [hmap] at h
  let G := fun z : A × Y => (z.1, z.2 - f z • g z)
  let B := fun b : A => (b, u b + t b • H z₀)
  have hG : AnalyticAt ℝ G z₀ := analyticAt_fst.prod (analyticAt_snd.fun_sub (hf.fun_smul hg))
  have hB : AnalyticAt ℝ B a := analyticAt_id.prod (hu.fun_add (ht.fun_smul analyticAt_const))
  have hcenter : B a = G z₀ := by simp [B, G, z₀, f, g, hzero]
  have heq (b : A) (q : Y) : G (b, q) = B b ↔ q = u b + t b • H (b, q) := by
    simp only [G, B, f, g, Prod.mk.injEq, true_and, smul_sub, sub_eq_iff_eq_add]
    abel_nf
  let e := ContinuousLinearEquiv.refl ℝ (A × Y)
  have hD : HasStrictFDerivAt G (e : A × Y →L[ℝ] A × Y) z₀ := by
    have h := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := z₀)).prodMk (hasStrictFDerivAt_snd.sub hd)
    rw [sub_zero] at h
    exact h
  let inv := hD.localInverse G e z₀
  have hInv : AnalyticAt ℝ inv (G z₀) :=
    (hD.toOpenPartialHomeomorph G).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source hG
      hD.hasFDerivAt.fderiv
  let Q := fun b => (inv (B b)).2
  refine ⟨Q, analyticAt_snd.comp (hInv.fun_comp_of_eq hB hcenter), ?_, ?_, ?_⟩
  · simp only [Q, hcenter, inv, hD.localInverse_apply_image, z₀]
  · have hnear : Tendsto B (𝓝 a) (𝓝 (G z₀)) := hcenter ▸ hB.continuousAt
    filter_upwards [hnear.eventually hD.eventually_right_inverse] with b hb
    have hfst : (inv (B b)).1 = b := congrArg Prod.fst hb
    apply (heq b (Q b)).mp
    have hpair : (b, Q b) = inv (B b) := Prod.ext hfst.symm rfl
    rwa [hpair]
  · filter_upwards [hD.eventually_left_inverse] with z hz hsol
    have h : G z = B z.1 := (heq z.1 z.2).mpr hsol
    rw [h] at hz
    exact (congrArg Prod.snd hz).symm

end Hilbert16.LocalFlow
