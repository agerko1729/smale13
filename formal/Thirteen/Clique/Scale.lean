module

public import Thirteen.Clique.Network

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators

def start (x : ℕ) : ℕ := 2^(2^(4^(x+6)))
def power (x : ℕ) : ℕ := 2^(x-34)
def a₀ (x : ℕ) : ℕ := 2^(2^(16*minimum x))
def p₀ (x : ℕ) : ℕ := 6*power x+1
def H (x : ℕ) : ℕ := 3200*(p₀ x+1)
def F (x : ℕ) : ℕ := 2^(2^(minimum x)+5)

theorem cost_le {x : ℕ} (hx : 40 ≤ x) : 2^20*1600*(p₀ x+1) ≤ 2^x ∧ H x ≤ 2^x := by
  have hp : 0 < power x := by unfold power; positivity
  have he : 2^x = 2^34*power x := by
    unfold power
    rw [←pow_add,Nat.add_sub_of_le (by omega : 34 ≤ x)]
  unfold H p₀
  simp only [he, Nat.reducePow]
  omega

theorem bits_le (x : ℕ) : 2^(Sums.bits (minimum x)) ≤ a₀ x := by
  have hk := large_min x
  apply Nat.pow_le_pow_right (by decide)
  unfold Sums.bits
  rw [show 8 = (2:ℕ)^3 by decide,show 16^(minimum x) = 2^(4*minimum x) by rw [pow_mul]; rfl,
    ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_le {x : ℕ} (hx : 40 ≤ x) :
    10*depth (H x) (order (2*x)) ≤ 2^(minimum x) := by
  have hk := large_min x
  have hh := (cost_le hx).2
  have hp : 0 < 2^x := by positivity
  have h₁ : 30*(3*H x+6) ≤ 2^(x+9) := by
    rw [pow_add]
    simp only [Nat.reducePow]
    omega
  have h₂ : Boson.K (2*x) = 2^(4^x) := by rw [Boson.K,pow_mul 2 2 x]; rfl
  unfold depth Sums.Denoms.depth order
  calc
    _ = (Boson.K (2*x)-1) * (30*(3*H x+6)) := by ring
    _ ≤ 2^(4^x) * 2^(x+9) := Nat.mul_le_mul (by rw [h₂]; omega) h₁
    _ = 2^(4^x+(x+9)) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold minimum at hk ⊢; omega)

theorem growth_le {x : ℕ} (hx : 40 ≤ x) :
    2^(10*depth (H x) (order (2*x))) + 2*2^(H x) + 8 + 9*2^(10*order (2*x)) ≤ F x := by
  have h := depth_le hx
  let A := 2^minimum x
  have h₁ : 2^(10*depth (H x) (order (2*x))) ≤ 2^A := Nat.pow_le_pow_right (by decide) h
  have he : order (2*x) ≤ depth (H x) (order (2*x)) := by
    unfold depth Sums.Denoms.depth
    apply Nat.le_mul_of_pos_right
    omega
  have hi := large_min x
  have h₂ : 2^(10*order (2*x)) ≤ 2^A :=
    Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ he).trans h)
  have h₃ : 2^(H x) ≤ 2^A := Nat.pow_le_pow_right (by decide)
    ((cost_le hx).2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hp : 0 < 2^A := by positivity
  unfold F
  rw [pow_add]
  change _ ≤ 2^A*32
  omega

theorem scale_cost (x : ℕ) : 101*(F x)^2 ≤ a₀ x := by
  have hk := large_min x
  have ht : minimum x < 2^(minimum x) := Nat.lt_two_pow_self
  have he : 7+(2^(minimum x)+5)*2 ≤ 2^(16*minimum x) := by
    calc
      _ ≤ 2^(minimum x)*2^2 := by omega
      _ = 2^(minimum x+2) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold F
  calc
    _ ≤ 2^7*(2^(2^(minimum x)+5))^2 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(7+(2^(minimum x)+5)*2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem scale_degree (x : ℕ) : (a₀ x)^3 ≤ start x := by
  have hk := large_min x
  have ht : 20*minimum x ≤ 4^(x+6) := by
    unfold minimum
    rw [pow_add]
    simp only [Nat.reducePow]
    omega
  unfold a₀ start
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^(16*minimum x)*2^2 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(16*minimum x+2) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end Thirteen.Clique
