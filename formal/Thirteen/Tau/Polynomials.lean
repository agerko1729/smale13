module

public import Thirteen.Tau.Grid
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators

/-- Raw integer monomials may collide in degree or vanish. -/
def sparse {t : ℕ} (a : Fin t → ℤ) (d : Fin t → ℕ) : Polynomial ℤ :=
  ∑ l, Polynomial.monomial (d l) (a l)

theorem sparse_card {t : ℕ} (a : Fin t → ℤ) (d : Fin t → ℕ) :
    (sparse a d).support.card ≤ t := by
  have h : (sparse a d).support ⊆ Finset.univ.image d := by
    intro w hw
    by_contra hn
    apply Polynomial.mem_support_iff.mp hw
    rw [sparse, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro l hl
    have hne : d l ≠ w := fun e => hn (Finset.mem_image.mpr ⟨l,hl,e⟩)
    rw [Polynomial.coeff_monomial, ite_eq_right hne]
  exact (Finset.card_le_card h).trans
    ((Finset.card_image_le).trans_eq (Fintype.card_fin t))

/-- A common shift of all the rounded rates makes every degree nonnegative. -/
def factor {t : ℕ} (N : ℕ) (H : ℤ) (c b : Fin t → ℝ) : Polynomial ℤ :=
  sparse (fun l => roundInt N (c l)) (fun l => (roundInt N (b l)-H).toNat)

theorem factor_eval {t : ℕ} (N : ℕ) (H : ℤ) (c b : Fin t → ℝ)
    (h : ∀ l, H ≤ roundInt N (b l)) (s : ℝ) :
    ((factor N H c b).map (Int.castRingHom ℝ)).eval (Real.exp (s/((N : ℝ)+1))) =
      (((N : ℝ)+1)*Real.exp (-(H : ℝ)*s/((N : ℝ)+1))) *
        ∑ l, grid N (c l) * Real.exp (grid N (b l) * s) := by
  rw [factor, sparse, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he : ((roundInt N (b l)-H).toNat : ℝ) = (roundInt N (b l) : ℝ) - H := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (h l))
  have hx : ((roundInt N (b l)-H).toNat : ℝ) * (s/((N : ℝ)+1)) =
      -(H : ℝ)*s/((N : ℝ)+1) + grid N (b l)*s := by
    rw [he, grid]
    ring
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, ← Real.exp_nat_mul, hx, Real.exp_add]
  have hc : ((N : ℝ)+1)*grid N (c l) = roundInt N (c l) := by
    exact mul_div_cancel₀ _ (by positivity)
  change (roundInt N (c l) : ℝ) * _ = _
  rw [← hc]
  ring

/-- Clearing the common denominator contributes the same positive scalar
to every product at a given sample point. -/
theorem polynomial_samples {k m t R : ℕ} (c b : Fin k → Fin m → Fin t → ℝ)
    (x : Fin (R+1) → ℝ) (hx : StrictMono x)
    (hs : Alternates (fun i => SPS k m t c b (x i))) :
    ∃ P : Fin k → Fin m → Polynomial ℤ, (∀ i j, (P i j).support.card ≤ t) ∧
      ∃ y : Fin (R+1) → ℝ, StrictMono y ∧ (∀ i, 0 < y i) ∧
        Alternates (fun u => ((∑ i, ∏ j, P i j).map (Int.castRingHom ℝ)).eval (y u)) := by
  obtain ⟨N, hN⟩ := sample_grid c b x hs
  obtain ⟨H, hH⟩ := (Set.finite_range (fun w : Fin k × Fin m × Fin t =>
    roundInt N (b w.1 w.2.1 w.2.2))).bddBelow
  let P := fun i j => factor N H (c i j) (b i j)
  let y := fun u => Real.exp (x u/((N : ℝ)+1))
  let v := fun u => (((N : ℝ)+1)*Real.exp (-(H : ℝ)*x u/((N : ℝ)+1)))^m
  have hv (u) : 0 < v u := by dsimp [v]; positivity
  have he (u) : ((∑ i, ∏ j, P i j).map (Int.castRingHom ℝ)).eval (y u) =
      v u * SPS k m t (rounded N c) (rounded N b) (x u) := by
    simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.eval_finsetSum,
      Polynomial.eval_prod, SPS, rounded, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hf (j) := factor_eval N H (c i j) (b i j) (fun l => hH ⟨(i,j,l),rfl⟩) (x u)
    dsimp only [P, y]
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [← mul_pow]
  refine ⟨P, fun _ _ => sparse_card _ _, y, ?_, fun _ => Real.exp_pos _, ?_⟩
  · intro a b' hab
    exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (hx hab) (by positivity))
  · intro i
    dsimp only
    rw [he,he,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (hv _) (hv _)) (hN i)

end Thirteen.Tau
