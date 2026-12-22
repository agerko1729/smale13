module

public import Thirteen.Gaussian.Integer
public import Thirteen.Graph.Bits

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Contraction (vol restrict Part parts expand card_part expand_parts)
open Graph (total)
open Polynomial

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] {m : ℕ}
  (p : V → Fin m) (a b : V → ℕ)

/-- An inactive output bit contributes its positive power of four. -/
def charge (v : V) (x : Bool) : ℤ := if x then (-1)^a v else 4^b v

def full (x : V → Bool) : Polynomial ℤ :=
  C (∏ v, charge a b v (x v)) * X^(total a x)

def partialCharge (g : Fin m) (x : V → Bool) :=
  ∏ v, if p v = g then charge a b v (x v) else 1

def localWeight (g : Fin m) (x : V → Bool) : Polynomial ℤ :=
  C (partialCharge p a b g x) * X^(total a x)

omit [DecidableEq V] in
theorem full_eq (x : V → Bool) :
    full a b x = ∏ g, localWeight p a b g (restrict p g x) := by
  have hc : (∏ g, partialCharge p a b g (restrict p g x)) = ∏ v, charge a b v (x v) := by
    unfold partialCharge
    rw [Finset.prod_comm]
    simp [restrict]
  have ha : (∑ g, total a (restrict p g x)) = total a x := by
    unfold total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single (p v)]
    · simp [restrict]
    · intro g _ hg
      simp [restrict,hg.symm]
    · simp
  simp only [full,localWeight,Finset.prod_mul_distrib,←map_prod,hc,Finset.prod_pow_eq_pow_sum,ha]

def weightSum (A : F → (V → Bool) → ℤ) :=
  ∑ x : V → Bool, C (∏ f, A f x) * full a b x

def factor (L : Fin m → (V → Bool) → ℤ) (g : Fin m) :=
  ∑ z : Part p g, C (L g (expand p g z)) * localWeight p a b g (expand p g z)

theorem group_sum (L : Fin m → (V → Bool) → ℤ) :
    (∑ x : V → Bool, C (∏ g, L g (restrict p g x)) * full a b x) = ∏ g, factor p a b L g := by
  simp only [factor,Fintype.prod_sum]
  apply Fintype.sum_equiv (parts p)
  intro x
  rw [full_eq p, map_prod,← Finset.prod_mul_distrib]
  simp only [expand_parts]

theorem factor_card (L : Fin m → (V → Bool) → ℤ) (g : Fin m) :
    (factor p a b L g).support.card ≤ 2^(vol p g) := by
  let d := fun z : Part p g => total a (expand p g z)
  have h : (factor p a b L g).support ⊆ Finset.univ.image d := by
    intro w hw
    by_contra hn
    apply mem_support_iff.mp hw
    rw [factor,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro z hz
    have hne : d z ≠ w := fun e => hn (Finset.mem_image.mpr ⟨z,hz,e⟩)
    rw [localWeight,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,coeff_monomial,ite_eq_right hne]
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq (card_part p g))

theorem integer_product {k t : ℕ} (P : Fin k → V → Fin m) (L : Fin k → Fin m → (V → Bool) → ℚ)
    (A : F → (V → Bool) → ℤ) (ht : ∀ i g, 2^(vol (P i) g) ≤ t)
    (h : ∀ x, (∏ f, (A f x : ℚ)) = ∑ i, ∏ g, L i g (restrict (P i) g x)) :
    ∃ z : ℕ, 0 < z ∧ ∃ Y : Fin k → Fin m → Polynomial ℤ,
      (∀ i j, (Y i j).support.card ≤ t) ∧
      C (z:ℤ) * weightSum a b A = ∑ i, ∏ j, Y i j := by
  obtain ⟨z,hz,Z,hZ⟩ := clear_separate P L A h
  refine ⟨z,hz,fun i => factor (P i) a b (Z i),fun i j =>
    (factor_card (P i) a b (Z i) j).trans (ht i j),?_⟩
  simp only [weightSum,Finset.mul_sum,← mul_assoc,← map_mul,hZ,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => group_sum (P i) a b (Z i)

end
end Thirteen.Gaussian
