module

public import Sextic.PassageWeights
public import Sextic.PassageAction
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Dependence of endpoints on the width of a strip

The width index belongs to a first-countable parameter space `D`, and
may include a limiting width. The main and error time weights are
continuous in L¹. Solve on the Banach space of joint trajectories,
keeping the two amplitudes independent. Evaluation of the resulting
smooth family and of its label derivative is jointly continuous in
all variables, including the width.
-/

noncomputable section

open Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

namespace Family

abbrev Params := ℝ × ℝ × ℝ

variable {D : Type*} [TopologicalSpace D]

/-- Implicit inversion on an entire family of trajectories. -/
theorem fixed_point {A B : Joint D → Joint D} {a : ℝ}
    (hA : ContDiffAt ℝ ⊤ A (flat _ a)) (hB : ContDiffAt ℝ ⊤ B (flat _ a)) :
    ∃ X : Params → Joint D, ContDiffAt ℝ ⊤ X (a,0,0) ∧ X (a,0,0) = flat _ a ∧
      ∀ᶠ p in 𝓝 (a,0,0), X p = flat _ p.1 + p.2.1 • A (X p) + p.2.2 • B (X p) := by
  let x := flat (D × ℝ) a
  let R := fun p : Joint D × ℝ × ℝ =>
    (p.1 - p.2.1 • (A p.1 - A x) - p.2.2 • (B p.1 - B x), p.2)
  let S := fun p : Params => (flat (D × ℝ) p.1 + p.2.1 • A x + p.2.2 • B x, p.2)
  have hx : R (x,0,0) = (x,0,0) := by simp [R]
  have hs : S (a,0,0) = R (x,0,0) := by rw [hx]; simp [S, x]
  have hS : ContDiffAt ℝ ⊤ S (a,0,0) :=
    ((((flat _).contDiff.contDiffAt.comp _ contDiffAt_fst).add
      (contDiffAt_snd.fst.smul contDiffAt_const)).add
      (contDiffAt_snd.snd.smul contDiffAt_const)).prodMk contDiffAt_snd
  have hF : ContDiffAt ℝ ⊤ (fun p : Joint D × ℝ × ℝ => A p.1 - A x) (x,0,0) :=
    (hA.comp (f := Prod.fst) (x, (0 : ℝ), (0 : ℝ)) contDiffAt_fst).sub contDiffAt_const
  have hG : ContDiffAt ℝ ⊤ (fun p : Joint D × ℝ × ℝ => B p.1 - B x) (x,0,0) :=
    (hB.comp (f := Prod.fst) (x, (0 : ℝ), (0 : ℝ)) contDiffAt_fst).sub contDiffAt_const
  have hR : ContDiffAt ℝ ⊤ R (x,0,0) :=
    ((contDiffAt_fst.sub (contDiffAt_snd.fst.smul hF)).sub
      (contDiffAt_snd.snd.smul hG)).prodMk contDiffAt_snd
  let e := ContinuousLinearEquiv.refl ℝ (Joint D × ℝ × ℝ)
  have hd : HasFDerivAt R (e : _ →L[ℝ] _) (x,0,0) := by
    have h₁ := (hF.differentiableAt (by simp)).hasFDerivAt
    have h₂ := (hG.differentiableAt (by simp)).hasFDerivAt
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, (0 : ℝ), (0 : ℝ)))
    have h := ((hasFDerivAt_fst.sub (hsnd.fst.smul h₁)).sub
      (hsnd.snd.smul h₂)).prodMk hsnd
    convert h using 1
    apply ContinuousLinearMap.ext
    intro q
    simp [e]
  let g := hR.localInverse hd (by simp)
  let X := fun p => (g (S p)).1
  have hg : ContDiffAt ℝ ⊤ g (S (a,0,0)) := hs.symm ▸ hR.to_localInverse hd (by simp)
  have hgs : g (S (a,0,0)) = (x,0,0) := by rw [hs]; exact hR.localInverse_apply_image hd (by simp)
  refine ⟨X, (hg.comp _ hS).fst, congrArg Prod.fst hgs, ?_⟩
  have hright : ∀ᶠ q in 𝓝 (S (a,0,0)), R (g q) = q :=
    hs.symm ▸ (hR.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  filter_upwards [hS.continuousAt.eventually hright] with p hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change (g (S p)).2 = p.2 at h₂
  change X p - (g (S p)).2.1 • (A (X p) - A x) - (g (S p)).2.2 • (B (X p) - B x) =
    flat _ p.1 + p.2.1 • A x + p.2.2 • B x at h₁
  rw [h₂, smul_sub, smul_sub, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h₁
  exact h₁.trans (by abel)

/-- A derivative in a parameter direction has no loss of continuity in the width. -/
theorem evaluated_derivative {Y : Params → (D →ᵇ ℝ)} {p : Params}
    (hY : ContDiffAt ℝ ⊤ Y p) (d : D) :
    HasDerivAt (fun b => Y (b,p.2) d) (fderiv ℝ Y p (1,0,0) d) p.1 := by
  have h := (hY.differentiableAt (by simp)).hasFDerivAt
  have hb := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (evalCLM ℝ d).hasFDerivAt.comp_hasDerivAt _ (h.comp_hasDerivAt p.1 hb)

theorem evaluated_continuous {Y : Params → (D →ᵇ ℝ)} {p : Params}
    (hY : ContDiffAt ℝ ⊤ Y p) (d : D) :
    ContinuousAt (fun q : Params × D => Y q.1 q.2) (p,d) ∧
    ContinuousAt (fun q : Params × D => deriv (fun b => Y (b,q.1.2) q.2) q.1.1) (p,d) := by
  have he (A : Params → (D →ᵇ ℝ)) (hA : ContinuousAt A p) :
      ContinuousAt (fun q : Params × D => A q.1 q.2) (p,d) :=
    (hA.comp continuousAt_fst).eval continuousAt_snd
  refine ⟨he Y hY.continuousAt, ?_⟩
  have h : ContDiffAt ℝ ⊤ (fun q => fderiv ℝ Y q (1,0,0)) p :=
    (hY.fderiv_right le_top).clm_apply contDiffAt_const
  apply (he _ h.continuousAt).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (p,d)).eventually
    (hY.eventually (by simp))] with q hq
  exact (evaluated_derivative hq _).deriv

end Family

namespace Family

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]

/-- `w` and `e` are two L¹-continuous time weights. The factor
`p.2.1` is the perturbation. The auxiliary amplitude `p.2.2`
can be taken to zero with the width. -/
structure Patch (w e : Weights D) (F G H : D × ℝ → ℝ → ℝ) (a : ℝ) where
  state : Params → Joint D
  exitPoint : Params → (D →ᵇ ℝ)
  state_smooth : ContDiffAt ℝ ⊤ state (a,0,0)
  exit_smooth : ContDiffAt ℝ ⊤ exitPoint (a,0,0)
  state_zero : state (a,0,0) = flat _ a
  solves : ∀ᶠ p in 𝓝 (a,0,0), ∀ d,
    Tendsto (fun v => state p (d,v)) atBot (𝓝 p.1) ∧
    Tendsto (fun v => state p (d,v)) atTop (𝓝 (exitPoint p d)) ∧
    ∀ v, ContinuousAt (w.k d) v → ContinuousAt (e.k d) v →
      HasDerivAt (fun s => state p (d,s))
        (p.2.1 * (F (d,v) (state p (d,v)) * w.k d v + G (d,v) (state p (d,v)) * e.k d v) +
          p.2.2 * (H (d,v) (state p (d,v)) * e.k d v)) v

theorem exists_patch {w e : Weights D} {F G H : D × ℝ → ℝ → ℝ} {a : ℝ}
    (hF : Acts F a) (hG : Acts G a) (hH : Acts H a) : Nonempty (Patch w e F G H a) := by
  obtain ⟨A, hA, hA'⟩ := hF
  obtain ⟨B, hB, hB'⟩ := hG
  obtain ⟨C, hC, hC'⟩ := hH
  obtain ⟨X, hX, hX₀, hfix⟩ :=
    fixed_point ((w.volterra.contDiff.contDiffAt.comp _ hA).add
      (e.volterra.contDiff.contDiffAt.comp _ hB)) (e.volterra.contDiff.contDiffAt.comp _ hC)
  let E := fun p : Params => flat D p.1 +
    p.2.1 • (w.total (A (X p)) + e.total (B (X p))) + p.2.2 • e.total (C (X p))
  have hax : ContDiffAt ℝ ⊤ (A ∘ X) (a,0,0) := (hX₀.symm ▸ hA).comp _ hX
  have hbx : ContDiffAt ℝ ⊤ (B ∘ X) (a,0,0) := (hX₀.symm ▸ hB).comp _ hX
  have hcx : ContDiffAt ℝ ⊤ (C ∘ X) (a,0,0) := (hX₀.symm ▸ hC).comp _ hX
  have hE : ContDiffAt ℝ ⊤ E (a,0,0) :=
    (((flat D).contDiff.contDiffAt.comp _ contDiffAt_fst).add
      (contDiffAt_snd.fst.smul ((w.total.contDiff.contDiffAt.comp _ hax).add
        (e.total.contDiff.contDiffAt.comp _ hbx)))).add
      (contDiffAt_snd.snd.smul (e.total.contDiff.contDiffAt.comp _ hcx))
  refine ⟨⟨X, E, hX, hE, hX₀, ?_⟩⟩
  have hx := hX₀ ▸ hX.continuousAt.tendsto
  filter_upwards [hfix, hx.eventually hA', hx.eventually hB', hx.eventually hC']
    with p hp ha hb hc d
  have he : (fun v => X p (d,v)) = (fun v => p.1 +
      p.2.1 * (w.volterra (A (X p)) (d,v) + e.volterra (B (X p)) (d,v)) +
      p.2.2 * e.volterra (C (X p)) (d,v)) := by
    funext v
    have h := congrArg (fun z : Joint D => z (d,v)) hp
    simpa only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, flat_apply, Function.comp_apply] using h
  constructor
  · rw [he]
    have h := ((w.volterra_atBot (A (X p)) d).add
      (e.volterra_atBot (B (X p)) d)).const_mul p.2.1
    simpa using (h.const_add p.1).add ((e.volterra_atBot (C (X p)) d).const_mul p.2.2)
  constructor
  · rw [he]
    have h := ((w.volterra_atTop (A (X p)) d).add
      (e.volterra_atTop (B (X p)) d)).const_mul p.2.1
    simpa only [E, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, flat_apply] using
      (h.const_add p.1).add ((e.volterra_atTop (C (X p)) d).const_mul p.2.2)
  · intro v hwv hev
    rw [← ha, ← hb, ← hc, he]
    have h := ((w.volterra_derivative (A (X p)) d hwv).add
      (e.volterra_derivative (B (X p)) d hev)).const_mul p.2.1
    exact (h.const_add p.1).add ((e.volterra_derivative (C (X p)) d hev).const_mul p.2.2)

omit [FirstCountableTopology D] in
theorem Patch.stability {w e : Weights D} {F G H : D × ℝ → ℝ → ℝ} {a : ℝ}
    (P : Patch w e F G H a) :
    ∀ᶠ p in 𝓝 (a,0,0), ∀ d : D,
      DifferentiableAt ℝ (fun b => P.exitPoint (b,p.2) d) p.1 ∧
      ContinuousAt (fun q : Params × D => P.exitPoint q.1 q.2) (p,d) ∧
      ContinuousAt (fun q : Params × D => deriv (fun b => P.exitPoint (b,q.1.2) q.2) q.1.1)
        (p,d) := by
  filter_upwards [P.exit_smooth.eventually (by simp)] with p hp d
  exact ⟨(evaluated_derivative hp d).differentiableAt, evaluated_continuous hp d⟩

end Family

end Sextic.Passage
