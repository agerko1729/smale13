module

public import Thirteen.Graph.Convolution

@[expose] public section

namespace Thirteen.Graph
open scoped BigOperators

theorem digits_exist (M k d t : ℕ) (hk : k ≤ M) (hd : 0 < d)
    (ht : t < d^k) :
    ∃ x : Fin M → ℕ, (∀ i, x i < d) ∧ (∀ i, k ≤ i.val → x i = 0) ∧
      eval d x = t := by
  induction M generalizing k t with
  | zero =>
    have : k = 0 := by omega
    subst k
    have : t = 0 := by simpa using ht
    exact ⟨fun _ => 0, fun _ => hd, fun _ _ => rfl, by simp [eval, this]⟩
  | succ M ih =>
    cases k with
    | zero =>
      have : t = 0 := by simpa using ht
      exact ⟨fun _ => 0, fun _ => hd, fun _ _ => rfl, by simp [eval, this]⟩
    | succ k =>
      have ht' : t / d < d ^ k := by
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        simpa only [pow_succ] using ht
      obtain ⟨y, hy, hp, he⟩ := ih k (t/d) (by omega) ht'
      refine ⟨Fin.cons (t % d) y, ?_, ?_, ?_⟩
      · intro i; cases i using Fin.cases with
        | zero => simpa using Nat.mod_lt t hd
        | succ i => simpa using hy i
      · intro i; cases i using Fin.cases with
        | zero => simp
        | succ i => simpa using hp i
      · unfold eval
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, Fin.val_succ,
          pow_succ', Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
        change t % d + d * eval d y = t
        rw [he, Nat.mod_add_div]

def bitval {M : ℕ} (x : Fin M → Bool) : ℕ :=
  eval 2 (fun i => if x i then 1 else 0)

theorem bits_exist {M t : ℕ} (ht : t < 2^M) : ∃ x : Fin M → Bool, bitval x = t := by
  obtain ⟨y, hy, _, he⟩ := digits_exist M M 2 t le_rfl (by decide) ht
  refine ⟨fun i => decide (y i = 1), ?_⟩
  unfold bitval
  rw [← he]
  congr 1
  funext i
  by_cases h : y i = 1
  · simp [h]
  · have := hy i
    have h0 : y i = 0 := by omega
    simp [h0]

theorem padded_digits {M t : ℕ} (ht : t < 2^(M*(M/2))) :
    ∃ x : Fin M → ℕ, (∀ i, x i < 2^M) ∧ padded x ∧ eval (2^M) x = t := by
  rw [pow_mul] at ht
  obtain ⟨x, hx, hp, he⟩ := digits_exist M (M/2) (2^M) t (by omega) (Nat.pow_pos (by decide)) ht
  exact ⟨x, hx, fun i hi => hp i (by omega), he⟩

end Thirteen.Graph
