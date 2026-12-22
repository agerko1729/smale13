module

public import Thirteen.Boson.Cost

@[expose] public section

noncomputable section
namespace Thirteen.Boson
section


theorem K8 {x h : ℕ} (hh : 64*4^x ≤ h) :
    (K (2*x))^8 ≤ 2^h := by
  rw [K,←pow_mul,pow_mul 2 2 x]
  apply Nat.pow_le_pow_right (by decide)
  change 4^x*8 ≤ h
  omega

theorem linear_sq_le {h : ℕ} (hh : 64 ≤ h) : (16*h+1)^2 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have ha : 2*h ≤ h*h := Nat.mul_le_mul_right h (by omega)
    rw [pow_succ (2:ℕ) h]
    calc
      _ ≤ (16*h+1)^2 * 2 := by
        rw [show (16*(h+1)+1)^2 = 256*(h*h) + 544*h + 289 by ring,
            show (16*h+1)^2 = 256*(h*h)+32*h+1 by ring]
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem cost_scale {x h n W : ℕ} (_hx : 40 ≤ x) (hh : 64*4^x ≤ h)
    (hn : 2^h ≤ n) (hn' : n ≤ 2^(6*h))
    (hw : W*(K (2*x))^2 ≤ 4096*n*n) :
    2*(W+1) ≤ 2^(16*h) ∧
      (32*n/K (2*x)+1 + cost W (16*h) (2*x) (2*(K (2*x))^2))*2^x ≤ 2^20*n := by
  let k := K (2*x)
  have hk : 0 < k := lt_of_lt_of_le (by decide) (K_ge _)
  have hP : 2^x ≤ k := by
    apply le_trans _ (K_large x)
    simpa using Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2) (n := x)) (by decide : 1 ≤ 4)
  have hh' : 64 ≤ h := by
    have : 0 < 4^x := Nat.pow_pos (by decide)
    omega
  have h8 : k^8 ≤ n := (K8 hh).trans hn
  have hnP : 2^x ≤ n := by
    refine hP.trans (le_trans ?_ h8)
    simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 8)
  constructor
  · have hu : W ≤ 2^(12+12*h) := by
      calc
        _ ≤ W*k^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)
        _ ≤ 4096*n*n := hw
        _ ≤ 4096*(2^(6*h))*(2^(6*h)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hn'
        _ = _ := by rw [show (4096:ℕ)=2^12 by decide, ←pow_add,←pow_add]; congr 1; omega
    calc
      _ ≤ 4*2^(12+12*h) := by
        have : 0 < 2^(12+12*h) := Nat.pow_pos (by decide)
        omega
      _ = 2^(14+12*h) := by rw [show (4:ℕ)=2^2 by decide, ←pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : (16*h+1)*k^3 ≤ n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = (16*h+1)^2*k^6 := by ring
      _ ≤ _ := Nat.mul_le_mul ((linear_sq_le hh').trans hn)
         ((Nat.pow_le_pow_right hk (by decide : 6 ≤ 8)).trans h8)
  have hterm : (16*h+1)*(2*k^2)*2^x ≤ 2*n := by
    calc
      _ ≤ (16*h+1)*(2*k^2)*k := Nat.mul_le_mul_left _ hP
      _ = 2*((16*h+1)*k^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hr : Nat.sqrt (2*k^2*W) ≤ 128*n := by
    rw [←Nat.sqrt_eq (128*n)]
    apply Nat.sqrt_le_sqrt
    calc
      _ = 2*(W*k^2) := by ring
      _ ≤ 2*(4096*n*n) := Nat.mul_le_mul_left _ hw
      _ ≤ _ := by
        rw [show 2*(4096*n*n) = 8192*(n*n) by ring,show 128*n*(128*n) = 16384*(n*n) by ring]
        omega
  have hc := budget W (16*h) x (2*k^2)
  have ht : (32*n/k)*2^x ≤ 32*n :=
    (Nat.mul_le_mul_left _ hP).trans (Nat.div_mul_le_self _ _)
  change (32*n/k+1 + cost W (16*h) (2*x) (2*k^2))*2^x ≤ 2^20*n
  rw [add_mul,add_mul,one_mul]
  omega

end
end Thirteen.Boson
