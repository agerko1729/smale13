module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

@[expose] public section

noncomputable section
namespace Thirteen.Boson
section


def K (j : ℕ) : ℕ := 2^(2^j)

def cost (W H : ℕ) : ℕ → ℕ → ℕ
  | 0, M => 24*(M + Nat.sqrt (M*W))
  | j+1, M => cost W H j (M/2) + 24*((H+1)*M + Nat.sqrt (M/K j*W))

theorem K_ge (j : ℕ) : 2 ≤ K j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^j from Nat.one_le_pow _ _ (by decide))

theorem K_succ (j : ℕ) : K (j+1) = K j * K j := by
  rw [K,pow_succ,Nat.mul_two,pow_add]
  rfl

theorem K_even (j : ℕ) : Even (K j) := by
  induction j with
  | zero => exact ⟨1,rfl⟩
  | succ j ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n*K j,by rw [K_succ,←Nat.add_mul,←hn]⟩

end
end Thirteen.Boson
