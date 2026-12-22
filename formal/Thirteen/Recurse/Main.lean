module

public import Thirteen.Recurse.Iterate

@[expose] public section

noncomputable section
namespace Thirteen.Recurse

open scoped BigOperators
open Contraction Alphabet

/-- The number of groups stays fixed through the recurrence. The depth
and word size are equal, and all leaf slopes are subset sums of the
original bit slopes. -/
theorem contract {x h N : ℕ} (hx : 10 ≤ x) (hK : 100 * Alphabet.Q x ≤ h)
    (hα : 2^(2*h) ≤ N) (hγ : N*x ≤ 2^(6*h)) {V U F : Type}
    [Fintype U] [DecidableEq U] [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (p : Alphabet.Pack V U x) (I : F → Finset U) (A : F → (V → Bool) → ℝ)
    (hi : SparseIncidence N 1 (2^h) U F I (fun _ _ => 0))
    (ha : ∀ f y z, (∀ v, p.block v ∈ I f → y v = z v) → A f y = A f z)
    (c a : V → ℝ) (Z : ℝ → Prop) (ha₀ : ∀ y, Z (Contraction.slope a y)) :
    ∃ k : ℕ, 0 < k ∧ k^(2^x) ≤ 2^(4*N*x) ∧ Computed Z x k (weighted V F A c a) := by
  have hp : 0 < (2:ℕ)^h := by positivity
  have he : x < P x := Nat.lt_two_pow_self
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := params_le (by omega : 0 < x)
  have hh : x ≤ h := by omega
  let J := N/2^h
  have hs : Small N J I :=
    ⟨hi.size,by simpa only [one_mul] using hi.total,
      fun f => (Nat.le_div_iff_mul_le hp).mpr (hi.scope f),
      fun v => (Nat.le_div_iff_mul_le hp).mpr (hi.occ v)⟩
  have hb : 2*2^(Q x) ≤ J := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [← pow_succ',← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hα
  have hj : J*2^(h-x+x) ≤ N := by rw [Nat.sub_add_cancel hh]; exact Nat.div_mul_le_self _ _
  have hn : 2^(h+x) ≤ N := (Nat.pow_le_pow_right (by decide) (by omega)).trans hα
  obtain ⟨k,hk,hl,hcomp⟩ := can_iterate Z hx hK hb le_rfl hn hγ hj p I A hs ha c a ha₀
  refine ⟨k,hk,hl.trans (Nat.pow_le_pow_right (by decide) ?_),hcomp⟩
  simp only [budget,Nat.sub_self,pow_zero,mul_one]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms contract

end Thirteen.Recurse
