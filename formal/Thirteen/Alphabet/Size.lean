module

public import Thirteen.Sums.Size

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section

open Thirteen.Contraction

def P (x : ℕ) := 2^x
def m (x : ℕ) := 8*P x
def D (x : ℕ) := 64*P x
def R (x : ℕ) := 2*(64*x)*D x
def Q (x : ℕ) := D x*R x
def K (x : ℕ) := 100*x*Q x

theorem params_pos {x : ℕ} (hx : 0 < x) :
    0 < P x ∧ 0 < m x ∧ 0 < D x ∧ 0 < R x ∧ 0 < Q x ∧ 0 < K x := by
  unfold K Q R D m P
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

theorem params_le {x : ℕ} (hx : 0 < x) :
    P x ≤ m x ∧ m x ≤ D x ∧ D x ≤ R x ∧ R x ≤ Q x ∧ Q x ≤ K x := by
  obtain ⟨hp,_,hd,hr,hq,_⟩ := params_pos hx
  exact ⟨by unfold m; omega, Nat.mul_le_mul_right _ (by decide : 8 ≤ 64),
    Nat.le_mul_of_pos_left _ (by omega),Nat.le_mul_of_pos_left _ hd,
    Nat.le_mul_of_pos_left _ (by omega)⟩

theorem size_bounds {x : ℕ} (hx : 10 ≤ x) :
    4*(4*P x)*(m x*2^x) ≤ 2^(8*x) ∧ (Q x+1)*16*m x*(4*P x*2^x) ≤ 2^(64*x) := by
  let p := P x
  have hp : 1024 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have hx' : x ≤ p := Nat.lt_two_pow_self.le
  have hp' : 0 < p := by omega
  have hm : m x ≤ p^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega : 8 ≤ p)
  have hd : D x ≤ p^3 := by
    calc
      _ ≤ p*p*p := Nat.mul_le_mul_right _ (by nlinarith only [hp] : 64 ≤ p*p)
      _ = _ := by ring
  have hr : R x ≤ p^5 := by
    calc
      _ = 128*x*D x := by unfold R; ring
      _ ≤ p*p*(p^3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hx') hd
      _ = _ := by ring
  have hq : Q x+1 ≤ p^9 := by
    have ho := (params_pos (by omega : 0 < x)).2.2.2.2.1
    calc
      _ ≤ 2*Q x := by omega
      _ ≤ p*(p^3*p^5) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hd hr)
      _ = _ := by ring
  have hpw (l : ℕ) : 2^(l*x) = p^l := by rw [mul_comm,pow_mul]; rfl
  rw [hpw,hpw]
  constructor
  · calc
      _ = 16*p*m x*p := by unfold p P; ring
      _ ≤ p*p*p^2*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 16 ≤ p)) hm)
      _ = p^5 := by ring
      _ ≤ p^8 := Nat.pow_le_pow_right hp' (by decide)
  · calc
      _ = (Q x+1)*64*m x*(p*p) := by unfold p P; ring
      _ ≤ p^9*p*p^2*(p*p) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hq (by omega)) hm)
      _ = p^14 := by ring
      _ ≤ p^64 := Nat.pow_le_pow_right hp' (by decide)

theorem layout_size {x : ℕ} (hx : 10 ≤ x) :
    threshold 1 (Q x) (m x) ≤ 2^(K x) ∧ ((m x)^(Q x))^2 * 2^(Q x) ≤ 2^(K x) := by
  let u := x*Q x
  have hQ := (params_pos (by omega : 0 < x)).2.2.2.2.1
  have hu : Q x ≤ u := Nat.le_mul_of_pos_left _ (by omega)
  have hK : K x = 100*u := mul_assoc ..
  have hm : m x ≤ 2^(2*x) := by
    unfold m P
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ x))
  have hs (j : ℕ) : ((m x)^(Q x))^j ≤ 2^(2*u*j) := by
    calc
      _ ≤ ((2^(2*x))^(Q x))^j := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm _) _
      _ = _ := by rw [← pow_mul,← pow_mul]; unfold u; ring
  constructor
  · calc
      _ ≤ 2^2 * 2^(2*u*5) := Nat.mul_le_mul (by decide) (hs 5)
      _ = 2^(2+2*u*5) := by rw [pow_add]
      _ ≤ 2^(K x) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2^(2*u*2)*2^(Q x) := Nat.mul_le_mul_right _ (hs 2)
      _ = 2^(2*u*2+Q x) := by rw [pow_add]
      _ ≤ 2^(K x) := Nat.pow_le_pow_right (by decide) (by omega)

theorem base_size {x h N : ℕ} (hx : 0 < x) (hk : K x ≤ h)
    (hlo : 80*h^2 ≤ N) (hhi : N ≤ 2^(6*h)) :
    (Q x * (N * R x+1) * 4^m x)^(4*P x) ≤ 2^N := by
  obtain ⟨hp,_,_,_,_,hk'⟩ := params_pos hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := params_le hx
  have hh : 0 < h := by omega
  have he : h < 2^h := Nat.lt_two_pow_self
  have a : Q x ≤ 2^h := by omega
  have b : N*R x+1 ≤ 2^(7*h) := by
    have hN : 0 < N := by nlinarith only [hlo,hh]
    have hb : N*R x < 2^(6*h)*2^h :=
      (Nat.mul_lt_mul_of_pos_left (by omega : R x < 2^h) hN).trans_le
        (Nat.mul_le_mul_right _ hhi)
    rwa [← pow_add, show 6*h+h=7*h by omega] at hb
  have c : 4^m x ≤ 2^(2*h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^h * 2^(7*h) * 2^(2*h))^(4*P x) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul a b) c) _
    _ = 2^((10*h)*(4*P x)) := by rw [← pow_add,← pow_add, ← pow_mul]; ring
    _ ≤ 2^N := Nat.pow_le_pow_right (by decide) (by
      calc
        _ ≤ (10*h)*(4*h) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 80*h^2 := by nlinarith
        _ ≤ _ := hlo)


end
end Thirteen.Alphabet
