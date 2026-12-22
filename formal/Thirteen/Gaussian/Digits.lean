module

public import Thirteen.Graph.Bits

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Graph

theorem eval_cons {M : ℕ} (d : ℕ) (x : Fin (M+1) → ℕ) :
    eval d x = x 0 + d * eval d (fun i : Fin M => x i.succ) := by
  unfold eval
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,Finset.mul_sum]

theorem eval_unique {M d : ℕ} (x y : Fin M → ℕ)
    (hx : ∀ i, x i < d) (hy : ∀ i, y i < d) (he : eval d x = eval d y) : x = y := by
  induction M with
  | zero => exact Subsingleton.elim _ _
  | succ M ih =>
    rw [eval_cons,eval_cons] at he
    have h := congrArg (fun u => u%d) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at h
    have hp : 0 < d := Nat.zero_lt_of_lt (hx 0)
    have ht : eval d (fun i : Fin M => x i.succ) = eval d (fun i : Fin M => y i.succ) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      omega
    have hh := ih _ _ (fun i => hx i.succ) (fun i => hy i.succ) ht
    funext i
    exact Fin.cases h (fun u => congrFun hh u) i

theorem eval_small {M d k : ℕ} (hd : 0 < d) (x : Fin M → ℕ)
    (hx : ∀ i, x i < d) (hz : ∀ i, k ≤ i.val → x i = 0) : eval d x < d^k := by
  induction M generalizing k with
  | zero => simpa [eval] using Nat.pow_pos hd (n := k)
  | succ M ih =>
    cases k with
    | zero => simp [eval, show ∀ i, x i = 0 from fun i => hz i (by omega)]
    | succ k =>
      rw [eval_cons,pow_succ']
      have hh := ih (k := k) (fun i => x i.succ) (fun i => hx _) (fun i hi => hz _ (by simpa))
      exact (Nat.add_lt_add_right (hx 0) _).trans_le (by
        rw [← mul_one_add]
        exact Nat.mul_le_mul_left _ (by omega))

theorem bits_unique {M : ℕ} : Function.Injective (bitval (M := M)) := by
  intro x y h
  have hi (x : Fin M → Bool) (i : Fin M) : (if x i then 1 else 0) < 2 := by
    cases x i <;> decide
  have e := eval_unique _ _ (hi x) (hi y) h
  funext i
  have := congrFun e i
  cases a : x i <;> cases b : y i <;> simp_all

theorem decode_unique {r : ℕ} : Function.Injective (decode (r := r)) := by
  intro x y h
  funext ⟨b,j,i,k⟩
  exact congrFun (bits_unique (congrFun (congrFun (congrFun h b) j) i)) k

end
end Thirteen.Gaussian
