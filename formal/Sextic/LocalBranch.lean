module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Local inverse branches for a family of real or complex scalar maps. -/

noncomputable section

open Set Filter Topology

namespace Sextic

variable {𝕂 X : Type*} [RCLike 𝕂] [NormedAddCommGroup X] [NormedSpace 𝕂 X]

/-- Differentiate in the scalar argument with the parameter held fixed. -/
def vertical (F : X × 𝕂 → 𝕂) (p : X × 𝕂) : 𝕂 :=
  deriv (fun z => F (p.1, z)) p.2

theorem vertical_eq {F : X × 𝕂 → 𝕂} {p : X × 𝕂} (h : DifferentiableAt 𝕂 F p) :
    vertical F p = fderiv 𝕂 F p (0, 1) := by
  have hpair := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (h.hasFDerivAt.comp_hasDerivAt p.2 hpair).deriv

theorem vertical_contDiffAt {F : X × 𝕂 → 𝕂} {p : X × 𝕂} (h : ContDiffAt 𝕂 ⊤ F p) :
    ContDiffAt 𝕂 ⊤ (vertical F) p := by
  have he : vertical F =ᶠ[𝓝 p] fun q => fderiv 𝕂 F q (0, 1) := by
    filter_upwards [h.eventually (by simp)] with q hq
    exact vertical_eq (hq.differentiableAt (by simp))
  exact ((h.fderiv_right le_top).clm_apply contDiffAt_const).congr_of_eventuallyEq he

/-- Analytic inversion in the variable `z`, with the parameter unchanged.
The two local identities give existence and local uniqueness, respectively. -/
theorem local_branch [FiniteDimensional 𝕂 X] {F : X × 𝕂 → 𝕂} {p : X × 𝕂}
    (h : ContDiffAt 𝕂 ⊤ F p) (hn : vertical F p ≠ 0) :
    ∃ H : X × 𝕂 → 𝕂, ContDiffAt 𝕂 ⊤ H (p.1, F p) ∧ H (p.1, F p) = p.2 ∧
      (∀ᶠ q in 𝓝 (p.1, F p), F (q.1, H q) = q.2 ∧ vertical F (q.1, H q) ≠ 0) ∧
      (∀ᶠ q in 𝓝 p, H (q.1, F q) = q.2) := by
  have : CompleteSpace X := FiniteDimensional.complete 𝕂 X
  let G := fun q : X × 𝕂 => (q.1, F q)
  let L := (ContinuousLinearMap.fst 𝕂 X 𝕂).prod (fderiv 𝕂 F p)
  have hG : ContDiffAt 𝕂 ⊤ G p := contDiffAt_fst.prodMk h
  have hd := h.differentiableAt (by simp)
  have hder : HasFDerivAt G L p := hasFDerivAt_fst.prodMk hd.hasFDerivAt
  have hzero : ∀ q : X × 𝕂, L q = 0 → q = 0 := by
    rintro ⟨a, b⟩ he
    have ha : a = 0 := congrArg Prod.fst he
    subst a
    have hb : fderiv 𝕂 F p (0, b) = 0 := congrArg Prod.snd he
    rw [show ((0 : X), b) = b • ((0 : X), (1 : 𝕂)) by simp, map_smul,
      ← vertical_eq hd, smul_eq_mul] at hb
    rw [(mul_eq_zero.mp hb).resolve_right hn]
    rfl
  have hinj : Function.Injective L := by
    intro q r he
    exact sub_eq_zero.mp (hzero (q - r) (by rw [map_sub, he, sub_self]))
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hE : HasFDerivAt G (E : _ →L[𝕂] _) p := hder
  let J := hG.localInverse hE (by simp)
  have hJ : ContDiffAt 𝕂 ⊤ J (G p) := hG.to_localInverse hE (by simp)
  have hJp : J (G p) = p := hG.localInverse_apply_image hE (by simp)
  have hleft : ∀ᶠ q in 𝓝 p, J (G q) = q := (hG.hasStrictFDerivAt' hE (by simp)).eventually_left_inverse
  have hright : ∀ᶠ q in 𝓝 (G p), G (J q) = q :=
    (hG.hasStrictFDerivAt' hE (by simp)).eventually_right_inverse
  have hreg : ∀ᶠ q in 𝓝 (G p), vertical F (J q) ≠ 0 :=
    (hJp ▸ hJ.continuousAt.tendsto).eventually ((vertical_contDiffAt h).continuousAt.eventually_ne hn)
  refine ⟨fun q => (J q).2, hJ.snd, congrArg Prod.snd hJp, ?_,
    hleft.mono fun _ he => congrArg Prod.snd he⟩
  filter_upwards [hright, hreg] with q he hne
  have he1 := congrArg Prod.fst he
  change (J q).1 = q.1 at he1
  rw [← he1, Prod.mk.eta]
  exact ⟨congrArg Prod.snd he, hne⟩

end Sextic
