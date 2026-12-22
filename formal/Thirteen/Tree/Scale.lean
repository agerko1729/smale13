module

public import Thirteen.Alphabet.Blocks
public import Thirteen.Alphabet.Size
public import Thirteen.Tree.Strong

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

open Sums (bits radix graph_scale bracket_bits mesh_slope)
open Recurse (Computed)

def K (x : ℕ) : ℕ := 100*Alphabet.Q x
def start (x : ℕ) : ℕ := 2^(2^(4^(x+15)*x))
def power (x : ℕ) : ℕ := 2^(x-16)
def a₀ (x : ℕ) : ℕ := 2^(2^(16*K x))
def p₀ (x : ℕ) : ℕ := 6*power x+1
def H (x : ℕ) : ℕ := 3200*(p₀ x+1)
def F (x : ℕ) : ℕ := cost (H x) x+2*2^(H x)+8+21*8^(64*x)

theorem H_le {x : ℕ} (hx : 16 ≤ x) : 2*H x ≤ 2^x := by
  have hp : 0 < power x := by unfold power; positivity
  have he : 2^x = 65536*power x := by
    unfold power
    rw [show 65536 = (2:ℕ)^16 by norm_num,← pow_add,Nat.add_sub_of_le hx]
  unfold H p₀
  omega

theorem K_eq (x : ℕ) : K x = 52428800*4^x*x := by
  unfold K Alphabet.Q Alphabet.R Alphabet.D Alphabet.P
  rw [show (4:ℕ)^x = 2^x*2^x by rw [← mul_pow]; rfl]
  ring

theorem large_K (x : ℕ) : 256*x ≤ K x := by
  rw [K_eq]
  apply Nat.mul_le_mul_right
  exact (by decide : 256 ≤ 52428800).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem bits_le {x : ℕ} (hx : 0 < x) : 2^(bits (K x)) ≤ a₀ x := by
  have hk := large_K x
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  rw [show 8 = (2:ℕ)^3 by decide,show 16^(K x) = 2^(4*K x) by rw [pow_mul]; rfl,
    ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_le {x : ℕ} (hx : 16 ≤ x) : 10*depth (H x) x ≤ 2^(K x) := by
  have hk := large_K x
  have hh := H_le hx
  have hp : 0 < 2^x := by positivity
  unfold depth Sums.Denoms.depth
  calc
    _ = 65^x * (10*(3*H x+6)) := by ring
    _ ≤ (2^7)^x * (2^7*2^x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) x) (by norm_num only [Nat.reducePow]; omega)
    _ = 2^(7*x+(7+x)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem F_le {x : ℕ} (hx : 16 ≤ x) : F x ≤ 2^(2^(K x)+5) := by
  have hk := large_K x
  have hh := H_le hx
  let A := 2^(K x)
  have hkA : K x < A := Nat.lt_two_pow_self
  have h₂ : 2^x ≤ A := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : cost (H x) x ≤ 2^A := Nat.pow_le_pow_right (by decide) (depth_le hx)
  have ha : 2^H x ≤ 2^A := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 8 ≤ 2^A := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 3 ≤ A)
  have hd : 8^(64*x) ≤ 2^A := by
    rw [show 8 = (2:ℕ)^3 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^A*32 := by unfold F; omega
    _ = _ := by rw [pow_add]; rfl


theorem scale_cost {x : ℕ} (hx : 16 ≤ x) : 101*(F x)^2 ≤ a₀ x := by
  have hk := large_K x
  have hK : K x < 2^(K x) := Nat.lt_two_pow_self
  have he : 7+(2^(K x)+5)*2 ≤ 2^(16*K x) := by
    calc
      _ ≤ 2^(K x)*2^2 := by omega
      _ = 2^(K x+2) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^7*(2^(2^(K x)+5))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (F_le hx) 2)
    _ = 2^(7+(2^(K x)+5)*2) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem scale_degree {x : ℕ} (hx : 16 ≤ x) : (a₀ x)^3 ≤ start x := by
  have hk := large_K x
  have ht : 20*K x ≤ 4^(x+15)*x := by
    rw [K_eq,pow_add]
    have h := Nat.mul_le_mul_right (4^x*x) (by norm_num : 20*52428800 ≤ 4^15)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using h
  unfold a₀ start
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^(16*K x)*2^2 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(16*K x+2) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)


end Thirteen.Tree
