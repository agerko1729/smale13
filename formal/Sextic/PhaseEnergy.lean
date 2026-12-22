module

public import Sextic.Phase
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# From phase to energy and the lower section

The index starts at zero, so the window centres are `m - (i.val + 1)`.
The energy and section charts are injective on the union of the reserved
phase windows. Their ordinary derivatives there are nowhere zero.
-/

noncomputable section

open Set Filter Topology

namespace Sextic

def phaseEnergy {m : ℕ} (e : Fin (m - 1) → ℝ) (i : Fin (m - 1)) (θ : ℝ) : ℝ :=
  (m : ℝ) - (i.val + 1 : ℕ) + 2 * e i * Real.cos θ

/-- The lower section point in unscaled coordinates at energy `s`. -/
def ordinate (m : ℕ) (R s : ℝ) : ℝ :=
  -2 * R - 2 * Real.sqrt (R * (R + s - m))

def phaseOrdinate {m : ℕ} (R : ℝ) (e : Fin (m - 1) → ℝ) (i : Fin (m - 1)) (θ : ℝ) : ℝ :=
  ordinate m R (phaseEnergy e i θ)

variable {m K : ℕ} {R : ℝ} {e : Fin (m - 1) → ℝ} {i j : Fin (m - 1)} {θ φ : ℝ}

theorem phaseEnergy_near (he : 0 < e i ∧ e i < 1 / 4) (θ : ℝ) :
    |phaseEnergy e i θ - ((m : ℝ) - (i.val + 1 : ℕ))| < 1 / 2 := by
  rw [phaseEnergy, add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos (by norm_num) he.1)]
  nlinarith [Real.abs_cos_le_one θ]

theorem phaseEnergy_bounds (he : 0 < e i ∧ e i < 1 / 4) (θ : ℝ) :
    0 < phaseEnergy e i θ ∧ phaseEnergy e i θ < m := by
  have h := abs_lt.mp (phaseEnergy_near he θ)
  have hi : ((i.val + 1 : ℕ) : ℝ) + 1 ≤ m := by
    exact_mod_cast (show i.val + 1 + 1 ≤ m by omega)
  have h1 : 1 ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
  constructor <;> linarith [h.1, h.2]

theorem phaseEnergy_separated (he : ∀ i, 0 < e i ∧ e i < 1 / 4)
    (hij : i < j) (θ φ : ℝ) : phaseEnergy e j φ < phaseEnergy e i θ := by
  have hi := (abs_lt.mp (phaseEnergy_near (he i) θ)).1
  have hj := (abs_lt.mp (phaseEnergy_near (he j) φ)).2
  have hgap : ((i.val + 1 : ℕ) : ℝ) + 1 ≤ ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show i.val + 1 + 1 ≤ j.val + 1 by omega)
  linarith

/-- No two distinct phase/window pairs have the same energy. -/
theorem phaseEnergy_inj (hK : 3 ≤ K) (he : ∀ i, 0 < e i ∧ e i < 1 / 4)
    (hθ : θ ∈ Icc (phaseLeft K) (phaseRight K))
    (hφ : φ ∈ Icc (phaseLeft K) (phaseRight K))
    (heq : phaseEnergy e i θ = phaseEnergy e j φ) : i = j ∧ θ = φ := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((phaseEnergy_separated he h θ φ).ne' heq).elim
  · subst j
    refine ⟨rfl, Real.injOn_cos (Ioo_subset_Icc_self (phase_interval_subset hK hθ))
      (Ioo_subset_Icc_self (phase_interval_subset hK hφ)) ?_⟩
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (he i).1.ne') (add_left_cancel heq)
  · exact ((phaseEnergy_separated he h φ θ).ne heq).elim

theorem phaseEnergy_contDiff (e : Fin (m - 1) → ℝ) (i : Fin (m - 1)) :
    ContDiff ℝ ⊤ (phaseEnergy e i) := by
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)

theorem phaseEnergy_hasStrictDerivAt (e : Fin (m - 1) → ℝ) (i : Fin (m - 1)) (θ : ℝ) :
    HasStrictDerivAt (phaseEnergy e i) (2 * e i * -Real.sin θ) θ :=
  ((Real.hasStrictDerivAt_cos θ).const_mul (2 * e i)).const_add _

theorem phaseEnergy_deriv_neg (hK : 3 ≤ K) (he : 0 < e i)
    (hθ : θ ∈ Icc (phaseLeft K) (phaseRight K)) : deriv (phaseEnergy e i) θ < 0 := by
  rw [(phaseEnergy_hasStrictDerivAt e i θ).hasDerivAt.deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) he)
    (neg_neg_of_pos (Real.sin_pos_of_mem_Ioo (phase_interval_subset hK hθ)))

private theorem radicand_pos (hR : (m : ℝ) < R) {s : ℝ} (hs : 0 < s) :
    0 < R * (R + s - m) :=
  mul_pos ((Nat.cast_nonneg m).trans_lt hR) (by linarith)

theorem ordinate_below (hR : (m : ℝ) < R) {s : ℝ} (hs : 0 < s) :
    ordinate m R s < -2 * R :=
  sub_lt_self _ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (radicand_pos hR hs)))

theorem ordinate_strictAntiOn (hR : (m : ℝ) < R) : StrictAntiOn (ordinate m R) (Ioi 0) := by
  intro x hx y _ hxy
  unfold ordinate
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.sqrt_lt_sqrt (radicand_pos hR hx).le
  exact mul_lt_mul_of_pos_left (by linarith) ((Nat.cast_nonneg m).trans_lt hR)

theorem ordinate_contDiffAt (hR : (m : ℝ) < R) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ⊤ (ordinate m R) s := by
  have hd : ContDiffAt ℝ ⊤ (fun s : ℝ => R * (R + s - m)) s :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).sub contDiffAt_const)
  exact contDiffAt_const.sub (contDiffAt_const.mul (hd.sqrt (radicand_pos hR hs).ne'))

theorem ordinate_hasStrictDerivAt (hR : (m : ℝ) < R) {s : ℝ} (hs : 0 < s) :
    HasStrictDerivAt (ordinate m R) (-2 * (R / (2 * Real.sqrt (R * (R + s - m))))) s := by
  have hd : HasStrictDerivAt (fun s : ℝ => R * (R + s - m)) R s := by
    simpa only [id_eq, mul_one, sub_zero, Pi.sub_apply] using
      (((hasStrictDerivAt_id s).const_add R).sub (hasStrictDerivAt_const s (m : ℝ))).const_mul R
  unfold ordinate
  simpa only [neg_mul] using
    (((hd.sqrt (radicand_pos hR hs).ne').const_mul 2).const_sub (-2 * R))

theorem ordinate_deriv_neg (hR : (m : ℝ) < R) {s : ℝ} (hs : 0 < s) :
    deriv (ordinate m R) s < 0 := by
  rw [(ordinate_hasStrictDerivAt hR hs).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by norm_num) (div_pos ((Nat.cast_nonneg m).trans_lt hR)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (radicand_pos hR hs))))

theorem phaseOrdinate_inj (hK : 3 ≤ K) (he : ∀ i, 0 < e i ∧ e i < 1 / 4)
    (hR : (m : ℝ) < R)
    (hθ : θ ∈ Icc (phaseLeft K) (phaseRight K))
    (hφ : φ ∈ Icc (phaseLeft K) (phaseRight K))
    (heq : phaseOrdinate R e i θ = phaseOrdinate R e j φ) : i = j ∧ θ = φ :=
  phaseEnergy_inj hK he hθ hφ ((ordinate_strictAntiOn hR).injOn
    (phaseEnergy_bounds (he i) θ).1 (phaseEnergy_bounds (he j) φ).1 heq)

theorem phaseOrdinate_contDiffAt (he : 0 < e i ∧ e i < 1 / 4)
    (hR : (m : ℝ) < R) (θ : ℝ) : ContDiffAt ℝ ⊤ (phaseOrdinate R e i) θ :=
  (ordinate_contDiffAt hR (phaseEnergy_bounds he θ).1).comp θ (phaseEnergy_contDiff e i).contDiffAt

theorem phaseOrdinate_deriv_pos (hK : 3 ≤ K) (he : 0 < e i ∧ e i < 1 / 4)
    (hR : (m : ℝ) < R) (hθ : θ ∈ Icc (phaseLeft K) (phaseRight K)) :
    0 < deriv (phaseOrdinate R e i) θ := by
  have hs := (phaseEnergy_bounds he θ).1
  have hA := ((ordinate_hasStrictDerivAt hR hs).hasDerivAt.differentiableAt.hasDerivAt).comp θ
    (phaseEnergy_hasStrictDerivAt e i θ).hasDerivAt.differentiableAt.hasDerivAt
  change 0 < deriv (ordinate m R ∘ phaseEnergy e i) θ
  rw [hA.deriv]
  exact mul_pos_of_neg_of_neg (ordinate_deriv_neg hR hs) (phaseEnergy_deriv_neg hK he.1 hθ)

end Sextic
