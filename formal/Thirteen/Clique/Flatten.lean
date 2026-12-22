module

public import Thirteen.Clique.Data
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
abbrev Labels (w : Weights I E) :=
  (i j : I) → (e : E) → Nat.Partition (w i j e)

def fromLabels (w : Weights I E) : Labels w × Labels w ≃ ((i : I) → States w i) where
  toFun z i := (z.1 i, fun j => z.2 j i)
  invFun x := (fun i => (x i).1, fun i j => (x j).2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem value_shared (w : Weights I E) (T : Tables w) (s : ℝ) :
    value w T s = ∑ x : Labels w, ∏ i, T i (x i, fun j => x j i) s := by
  classical
  have diag (x y : Labels w) :
      (∏ i, ∏ j, ∏ e, if x i j e = y i j e then (1:ℝ) else 0) =
        if y = x then 1 else 0 := by
    by_cases he : y = x
    · simp [he]
    · have h : ¬∀ i j e, x i j e = y i j e := by
        intro h
        exact he (funext fun i => funext fun j => funext fun e => (h i j e).symm)
      obtain ⟨i, j, e, hn⟩ := not_forall.mp h |>.imp fun i hi =>
        not_forall.mp hi |>.imp fun j hj => not_forall.mp hj
      rw [ite_eq_right he]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right hn)
  unfold value
  rw [← (fromLabels w).sum_comp, Fintype.sum_prod_type]
  change (∑ x : Labels w, ∑ y : Labels w, (∏ i, T i (x i, fun j => y j i) s) *
    ∏ i, ∏ j, ∏ e, if x i j e = y i j e then 1 else 0) = _
  simp only [diag, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

theorem expand_edges {U : I → I → E → Type} [∀ i j e, Fintype (U i j e)]
    (f : (i j : I) → (e : E) → U i j e → ℝ) :
    (∏ i, ∏ j, ∏ e, ∑ v, f i j e v) =
      ∑ v : ((i j : I) → (e : E) → U i j e), ∏ i, ∏ j, ∏ e, f i j e (v i j e) := by
  simp_rw [Fintype.prod_sum]

section
variable {X : I → Type} [∀ i, Fintype (X i)] (w : Weights I E)
  (P : (i : I) → X i → ℝ → ℝ)

abbrev Front (w : Weights I E) (X : I → Type) :=
  (i j : I) → (e : E) → Nat.Partition (w i j e) → X i → ℝ
abbrev Back (w : Weights I E) (X : I → Type) :=
  (i j : I) → (e : E) → Nat.Partition (w i j e) → X j → ℝ

variable (L : Front w X) (R : Back w X)

def merge : Tables w := fun i x s => ∑ v : X i,
  ((∏ j, ∏ e, L i j e (x.1 j e) v) * (∏ j, ∏ e, R j i e (x.2 j e) v)) * P i v s

theorem merge_eq (s : ℝ) :
    (∑ x : ((i : I) → X i), (∏ i, P i (x i) s) *
      ∏ i, ∏ j, ∏ e, ∑ v, L i j e v (x i) * R i j e v (x j)) =
    value w (merge w P L R) s := by
  rw [value_shared]
  simp_rw [expand_edges, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold merge
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.prod_mul_distrib]
  have swap : (∏ i, ∏ j, ∏ e, R i j e (p i j e) (x j)) =
      (∏ j, ∏ i, ∏ e, R i j e (p i j e) (x j)) := Finset.prod_comm
  rw [swap, mul_comm]

end

end Thirteen.Clique
