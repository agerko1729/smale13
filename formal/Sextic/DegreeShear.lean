module

public import Sextic.Degree
public import Sextic.Orbit.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The lift in (11)

The auxiliary field is a regular polynomial family at κ = 0.
For κ ≠ 0 the physical field is its pushforward by a global polynomial shear.
-/

noncomputable section

namespace Sextic.Degree

open Hilbert16 Set Filter
open scoped Topology

def physicalField (a : Data) (b : ℕ) (κ : ℝ) : Field :=
  ![(physical a b κ).1, (physical a b κ).2]

def clearedField (a : Data) : Field := ![(cleared a).1, (cleared a).2]

/-- Monomials after substitution. This polynomial expression extends to zero width. -/
def approx (b : ℕ) (κ : ℝ) (p : Poly) : Poly :=
  ∑ i ∈ p.support,
    MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ (i 0 % b)
      * (MvPolynomial.X 0 ^ b + MvPolynomial.C κ * MvPolynomial.X 1) ^ (i 0 / b)
      * MvPolynomial.X 1 ^ (i 1)

def approxField (a : Data) (b : ℕ) (κ : ℝ) : Field :=
  fun i => approx b κ (clearedField a i)

theorem physicalField_degree {b : ℕ} (hb : 2 ≤ b) (a : Data) (ha : a.bounded (b^2))
    (κ : ℝ) : DegreeLE (physicalField a b κ) (29*b-1) := by
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp (physical_degree hb a ha κ)
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

def shear (b : ℕ) (κ : ℝ) (x : Plane) : Plane := ![x 0, x 0 ^ b + κ * x 1]

def inverse (b : ℕ) (κ : ℝ) (x : Plane) : Plane := ![x 0, (x 1 - x 0 ^ b) / κ]

def push (b : ℕ) (κ : ℝ) (x v : Plane) : Plane :=
  ![v 0, (b : ℝ) * x 0 ^ (b-1) * v 0 + κ * v 1]

def pull (b : ℕ) (κ : ℝ) (x v : Plane) : Plane :=
  ![v 0, (v 1 - (b : ℝ) * x 0 ^ (b-1) * v 0) / κ]

theorem inverse_shear (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (x : Plane) :
    inverse b κ (shear b κ x) = x := by
  ext i
  fin_cases i <;> simp [inverse, shear, hk]

theorem shear_inverse (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (x : Plane) :
    shear b κ (inverse b κ x) = x := by
  ext i
  fin_cases i <;> simp [inverse, shear, mul_div_cancel₀ _ hk]

theorem shear_smooth (b : ℕ) (κ : ℝ) : ContDiff ℝ ⊤ (shear b κ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).pow b).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)))

theorem inverse_smooth (b : ℕ) (κ : ℝ) : ContDiff ℝ ⊤ (inverse b κ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).sub
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).pow b)).div_const κ

def shearHomeo (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) : Plane ≃ₜ Plane where
  toFun := shear b κ
  invFun := inverse b κ
  left_inv := inverse_shear b hk
  right_inv := shear_inverse b hk
  continuous_toFun := (shear_smooth b κ).continuous
  continuous_invFun := (inverse_smooth b κ).continuous

theorem eval_approx (b : ℕ) (κ : ℝ) (p : Poly) (x : Plane) :
    MvPolynomial.eval x (approx b κ p) =
      ∑ i ∈ p.support, p.coeff i * x 0 ^ (i 0 % b) * (x 0 ^ b + κ * x 1) ^ (i 0 / b)
        * x 1 ^ (i 1) := by
  simp [approx]

theorem eval_approx_zero (b : ℕ) (p : Poly) (x : Plane) :
    MvPolynomial.eval x (approx b 0 p) = MvPolynomial.eval x p := by
  rw [eval_approx, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.prod_univ_two, zero_mul, add_zero, ← pow_mul,
    mul_assoc (p.coeff i) _ _, ← pow_add, Nat.mod_add_div, mul_assoc]

theorem eval_compress_shear (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (p : Poly) (x : Plane) :
    MvPolynomial.eval (shear b κ x) (compress b κ p) = MvPolynomial.eval x (approx b κ p) := by
  have h : κ * x 1 * κ⁻¹ = x 1 := by rw [mul_comm κ, mul_assoc, mul_inv_cancel₀ hk, mul_one]
  simp [compress, shear, vertical, eval_approx, h]

theorem velocity_approx_zero (a : Data) (b : ℕ) :
    velocity (approxField a b 0) = velocity (clearedField a) := by
  ext x i
  exact eval_approx_zero b _ x

/-- Both physical components transform with the Jacobian of the shear. -/
theorem physical_velocity (a : Data) (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (x : Plane) :
    velocity (physicalField a b κ) (shear b κ x) =
      push b κ x (velocity (approxField a b κ) x) := by
  ext i
  fin_cases i
  · exact eval_compress_shear b hk _ x
  · simp [velocity, physicalField, physical, push, approxField, clearedField,
      eval_compress_shear b hk, show shear b κ x 0 = x 0 from rfl]

theorem hasDerivAt_shear {γ : ℝ → Plane} {t : ℝ} {v : Plane} (h : HasDerivAt γ v t)
    (b : ℕ) (κ : ℝ) : HasDerivAt (shear b κ ∘ γ) (push b κ (γ t) v) t := by
  have hx := hasDerivAt_pi.mp h 0
  have hy := hasDerivAt_pi.mp h 1
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact (hx.pow b).add (hy.const_mul κ)

theorem hasDerivAt_inverse {γ : ℝ → Plane} {t : ℝ} {v : Plane} (h : HasDerivAt γ v t)
    (b : ℕ) (κ : ℝ) : HasDerivAt (inverse b κ ∘ γ) (pull b κ (γ t) v) t := by
  have hx := hasDerivAt_pi.mp h 0
  have hy := hasDerivAt_pi.mp h 1
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact (hy.sub (hx.pow b)).div_const κ

theorem pull_push (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (x v : Plane) :
    pull b κ (shear b κ x) (push b κ x v) = v := by
  ext i
  fin_cases i <;> simp [shear, pull, push, hk]

theorem approx_velocity (a : Data) (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) (x : Plane) :
    velocity (approxField a b κ) (inverse b κ x) =
      pull b κ x (velocity (physicalField a b κ) x) := by
  conv_rhs => rw [← shear_inverse b hk x, physical_velocity _ _ hk, pull_push _ hk]

theorem solves_shear {a : Data} {b : ℕ} {κ : ℝ} (hk : κ ≠ 0) {γ : ℝ → Plane}
    (h : Solves (approxField a b κ) γ) : Solves (physicalField a b κ) (shear b κ ∘ γ) := by
  intro t
  rw [Function.comp_apply, physical_velocity _ _ hk]
  exact hasDerivAt_shear (h t) b κ

theorem solves_inverse {a : Data} {b : ℕ} {κ : ℝ} (hk : κ ≠ 0) {γ : ℝ → Plane}
    (h : Solves (physicalField a b κ) γ) : Solves (approxField a b κ) (inverse b κ ∘ γ) := by
  intro t
  rw [Function.comp_apply, approx_velocity _ _ hk]
  exact hasDerivAt_inverse (h t) b κ

private theorem periodic_image {V W : Field} (e : Plane ≃ₜ Plane)
    (h : ∀ γ, Solves V γ → Solves W (e ∘ γ)) {C : Set Plane} (hC : PeriodicOrbit V C) :
    PeriodicOrbit W (e '' C) := by
  obtain ⟨γ, hs, ⟨t, ht⟩, ⟨T, hT, hp⟩, rfl⟩ := hC
  exact ⟨e ∘ γ, h γ hs, ⟨t, e.injective.ne ht⟩, ⟨T, hT, fun s => congrArg e (hp s)⟩,
    range_comp _ _⟩

private theorem cycle_image {V W : Field} (e : Plane ≃ₜ Plane)
    (h : ∀ γ, Solves V γ → Solves W (e ∘ γ)) (h' : ∀ γ, Solves W γ → Solves V (e.symm ∘ γ))
    {C : Set Plane} (hC : LimitCycle V C) : LimitCycle W (e '' C) := by
  obtain ⟨horb, U, hU, hCU, hiso⟩ := hC
  refine ⟨periodic_image e h horb, e '' U, e.isOpenMap U hU, image_mono hCU, ?_⟩
  intro D hD hDU
  have hs : e.symm '' D ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hDU hy
    simpa using hx
  rw [← hiso _ (periodic_image e.symm h' hD) hs, image_image]
  simp

theorem limitCycle_shear {a : Data} {b : ℕ} {κ : ℝ} (hk : κ ≠ 0) {C : Set Plane}
    (hC : LimitCycle (approxField a b κ) C) :
    LimitCycle (physicalField a b κ) (shear b κ '' C) :=
  cycle_image (shearHomeo b hk) (fun _ => solves_shear hk) (fun _ => solves_inverse hk) hC

theorem limitCycle_inverse {a : Data} {b : ℕ} {κ : ℝ} (hk : κ ≠ 0) {C : Set Plane}
    (hC : LimitCycle (physicalField a b κ) C) :
    LimitCycle (approxField a b κ) (inverse b κ '' C) :=
  cycle_image (shearHomeo b hk).symm (fun _ => solves_inverse hk) (fun _ => solves_shear hk) hC

theorem limitCycles_encard_eq (a : Data) (b : ℕ) {κ : ℝ} (hk : κ ≠ 0) :
    (limitCycles (physicalField a b κ)).encard = (limitCycles (approxField a b κ)).encard := by
  apply le_antisymm
  · rw [← (shearHomeo b hk).symm.injective.image_injective.encard_image
        (limitCycles (physicalField a b κ))]
    apply encard_le_encard
    rintro _ ⟨C, hC, rfl⟩
    exact limitCycle_inverse hk hC
  · rw [← (shearHomeo b hk).injective.image_injective.encard_image
        (limitCycles (approxField a b κ))]
    apply encard_le_encard
    rintro _ ⟨C, hC, rfl⟩
    exact limitCycle_shear hk hC

theorem approx_smooth (a : Data) (b : ℕ) :
    ContDiff ℝ ⊤ (fun w : ℝ × Plane => velocity (approxField a b w.1) w.2) := by
  apply contDiff_pi.mpr
  intro j
  simp only [velocity, approxField, eval_approx]
  apply ContDiff.sum
  intro i hi
  have hx : ContDiff ℝ ⊤ (fun w : ℝ × Plane => w.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).comp contDiff_snd
  have hy : ContDiff ℝ ⊤ (fun w : ℝ × Plane => w.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).comp contDiff_snd
  exact ((contDiff_const.mul (hx.pow _)).mul (((hx.pow b).add
    (contDiff_fst.mul hy)).pow _)).mul (hy.pow _)

theorem approx_deriv_continuous (a : Data) (b : ℕ) :
    Continuous (fun w : ℝ × Plane => fderiv ℝ (velocity (approxField a b w.1)) w.2) := by
  have hproj : ContDiff ℝ ⊤ (fun w : (ℝ × Plane) × Plane => (w.1.1, w.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h := (approx_smooth a b).comp hproj
  exact Continuous.fderiv (f := fun w : ℝ × Plane => velocity (approxField a b w.1))
    h continuous_snd le_top

private theorem uniformOn_compact {E : Type*} [UniformSpace E] {f : ℝ → Plane → E}
    (h : Continuous (Function.uncurry f)) {s : Set Plane} (hs : IsCompact s) :
    TendstoUniformlyOn f (f 0) (𝓝 0) s := by
  let F : C(ℝ × Plane, E) := ⟨Function.uncurry f, h⟩
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (F.curry.continuous.tendsto 0) s hs

/-- Compact convergence of the pulled-back fields and their full spatial Fréchet
derivatives in the operator norm. -/
theorem approx_tendsto_C1 (a : Data) (b : ℕ) {s : Set Plane} (hs : IsCompact s) :
    TendstoUniformlyOn (fun κ => velocity (approxField a b κ))
      (velocity (clearedField a)) (𝓝 0) s ∧
    TendstoUniformlyOn (fun κ => fderiv ℝ (velocity (approxField a b κ)))
      (fderiv ℝ (velocity (clearedField a))) (𝓝 0) s := by
  rw [← velocity_approx_zero a b]
  exact ⟨uniformOn_compact (f := fun κ => velocity (approxField a b κ))
      (approx_smooth a b).continuous hs,
    uniformOn_compact (f := fun κ => fderiv ℝ (velocity (approxField a b κ)))
      (approx_deriv_continuous a b) hs⟩

end Sextic.Degree
