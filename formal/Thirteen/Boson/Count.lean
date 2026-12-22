module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Thirteen.Boson
open scoped BigOperators
section


theorem weighted_counts (m : ℕ) (p : Multiset ℕ)
    (hp : ∀ i ∈ p, 0 < i ∧ i ≤ m) :
    (∑ i : Fin m, (i.val+1) * p.count (i.val+1)) = p.sum := by
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons a p ih =>
    obtain ⟨ha,hb⟩ := hp a (by simp)
    have hi := ih (fun i h => hp i (by simp [h]))
    let b : Fin m := ⟨a-1,by omega⟩
    have he : b.val+1 = a := by dsimp [b]; omega
    have eq (i : Fin m) : (i.val+1) * (a ::ₘ p).count (i.val+1) =
        (if i=b then a else 0) + (i.val+1)*p.count (i.val+1) := by
      by_cases h : i = b
      · subst i
        simp [he, mul_add, add_comm]
      · have hn : i.val+1 ≠ a := fun hh => h (Fin.ext (by omega))
        simp [h,hn]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,hi]
    simp

variable {m : ℕ}

theorem counts_eq (p : Nat.Partition m) :
    (∑ i : Fin m, (i.val+1)*p.parts.count (i.val+1)) = m := by
  rw [weighted_counts m p.parts (fun _ h => ⟨p.parts_pos h,Nat.Partition.le_of_mem_parts h⟩),
    p.parts_sum]

def tally (p : Nat.Partition m) (i : Fin m) : Fin (m+1) :=
  ⟨p.parts.count (i.val+1),by
    have h : (i.val+1)*p.parts.count (i.val+1) ≤ m := by
      apply le_trans _ (counts_eq p).le
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((j.val+1)*p.parts.count (j.val+1))) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by omega)).trans h)⟩

theorem tally_injective : Function.Injective (tally (m := m)) := by
  intro p q he
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro a
  by_cases h : 0 < a ∧ a ≤ m
  · let i : Fin m := ⟨a-1,by omega⟩
    have hi : i.val+1 = a := by dsimp [i]; omega
    simpa [tally,hi] using congrArg Fin.val (congrFun he i)
  · have hn (r : Nat.Partition m) : a ∉ r.parts :=
      fun hr => h ⟨r.parts_pos hr,Nat.Partition.le_of_mem_parts hr⟩
    simp [hn]

/-- Bounding the weighted partition count by independent geometric sums. -/
theorem count_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Fintype.card (Nat.Partition m) * x^m ≤
      ∏ i : Fin m, ∑ j : Fin (m+1), (x^(i.val+1))^j.val := by
  let f (p : Fin m → Fin (m+1)) : ℝ := ∏ i, (x^(i.val+1))^(p i).val
  have hu (p : Nat.Partition m) : f (tally p) = x^m := by
    simp only [f,tally,←pow_mul,Finset.prod_pow_eq_pow_sum,counts_eq]
  rw [Fintype.prod_sum]
  change _ ≤ ∑ p, f p
  calc
    _ = ∑ p : Nat.Partition m, f (tally p) := by simp [hu]
    _ = ∑ p ∈ Finset.univ.image tally, f p :=
      (Finset.sum_image (fun _ _ _ _ h => tally_injective h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro p _ _
        unfold f
        exact Finset.prod_nonneg (fun i _ => pow_nonneg (pow_nonneg hx _) _))

end
end Thirteen.Boson
