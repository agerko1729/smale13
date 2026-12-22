module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Thirteen.Boson
open scoped BigOperators
section


/-- Record a subset of distinct parts larger than one. Pad by ones. -/
def binaryParts (t : ℕ) (s : Finset (Fin t)) : Multiset ℕ :=
  s.val.map (fun i => i.val + 2)

theorem binary_sum (t : ℕ) (s : Finset (Fin t)) :
    (binaryParts t s).sum ≤ (t+2)^2 := by
  change (∑ i ∈ s, (i.val + 2)) ≤ _
  calc
    _ ≤ ∑ _ ∈ s, (t+2) := Finset.sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      have h : s.card ≤ t := by simpa using Finset.card_le_univ s
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,pow_two]
      exact Nat.mul_le_mul_right _ (by omega)

def binary (t : ℕ) (s : Finset (Fin t)) : Nat.Partition ((t+2)^2) where
  parts := binaryParts t s + Multiset.replicate ((t+2)^2 - (binaryParts t s).sum) 1
  parts_pos := by
    intro a ha
    rcases Multiset.mem_add.mp ha with h|h
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
      omega
    · have := Multiset.eq_of_mem_replicate h
      omega
  parts_sum := by simp [Multiset.sum_replicate,Nat.add_sub_of_le (binary_sum t s)]

theorem binary_mem (t : ℕ) (s : Finset (Fin t)) (i : Fin t) :
    i.val + 2 ∈ (binary t s).parts ↔ i ∈ s := by
  simp [binary,binaryParts,Multiset.mem_replicate,← Fin.ext_iff]

theorem embed (t : ℕ) :
    2^t ≤ Fintype.card (Nat.Partition ((t+2)^2)) := by
  have hinj : Function.Injective (binary t) := by
    intro s u he
    ext i
    rw [← binary_mem,he,binary_mem]
  simpa [Fintype.card_finset] using Fintype.card_le_of_injective _ hinj

end
end Thirteen.Boson
