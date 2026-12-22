module

public import Thirteen.Recurse.Data
public import Thirteen.Alphabet.Size

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open scoped BigOperators
section


open Contraction (Layout Split Box vol part Tag threshold layout Occ occ_card low combine)
open Alphabet (P m D R Q Label params_pos params_le)
open Sums (selection_size tag_size sharp_tail kernel_size)

theorem recursion_layout {x h : ℕ} (hx : 10 ≤ x) (hk : 100*Q x ≤ h) :
    threshold 1 (Q x) 64 ≤ 2^(h-x) ∧ (64^(Q x))^2 * 2^(Q x) ≤ 2^h := by
  have he : x < P x := Nat.lt_two_pow_self
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := params_le (by omega : 0 < x)
  have hh (u : ℕ) : (64^(Q x))^u = 2^(6*Q x*u) := by
    change ((2^6)^(Q x))^u = _
    rw [← pow_mul,← pow_mul,mul_assoc]
  constructor
  · calc
      _ ≤ 2^2 * (64^(Q x))^5 := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(2+6*Q x*5) := by rw [hh,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [hh,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem growth (h : ℕ) (hh : 20 ≤ h) : 80*h^2 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ 2]
    nlinarith only [ih,hh]

private theorem base_size {x h n : ℕ} (hx : 10 ≤ x) (hk : 100*Q x ≤ h)
    (hn : 2^h ≤ n) (hu : n*x ≤ 2^(6*h)) :
    (Q x * (n*R x+1))^(4*P x) ≤ 2^(n*x) := by
  obtain ⟨hp,_,_,_,_,_⟩ := params_pos (by omega : 0 < x)
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := params_le (by omega : 0 < x)
  have he : h < 2^h := Nat.lt_two_pow_self
  have hnx : n ≤ n*x := Nat.le_mul_of_pos_right _ (by omega)
  have a : Q x ≤ 2^h := by omega
  have b : n*R x+1 ≤ 2^(7*h) := by
    have hb : n*R x < 2^(6*h)*2^h :=
      (Nat.mul_lt_mul_of_pos_left (by omega : R x < 2^h) (by omega : 0 < n)).trans_le
        (Nat.mul_le_mul_right _ (hnx.trans hu))
    rwa [← pow_add, show 6*h+h=7*h by omega] at hb
  calc
    _ ≤ (2^h * 2^(7*h))^(4*P x) := Nat.pow_le_pow_left (Nat.mul_le_mul a b) _
    _ = 2^((8*h)*(4*P x)) := by rw [← pow_add,← pow_mul,show h+7*h=8*h by omega]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      calc
        _ ≤ (8*h)*(4*h) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 80*h^2 := by nlinarith
        _ ≤ _ := (growth h (by omega)).trans (hn.trans hnx))


/-- At each recursive step the number of groups stays fixed at 64. -/
theorem prepare {B F : Type} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]
    {I : F → Finset B} {x h n J : ℕ} (hx : 10 ≤ x) (hK : 100*Q x ≤ h)
    (hn : 2^h ≤ n) (hu : n*x ≤ 2^(6*h)) (hj : J*2^(h-x) ≤ n) (hs : Small n J I) :
    ∃ (b E : ℕ) (L : Layout I (Q x) 64 b) (_ : Split (Q x) (R x) E),
      Fintype.card (Box (Q x) 64 b) * 2^(Q x) ≤ 4*n ∧
      (∀ j g, vol (part L j) g * 64 ≤ 2*n) ∧
      (Alphabet.count I (Tag (Q x) 64 b E) x (Q x) 64 (n*R x) (n / D x)) ^ (2^x) ≤ 2^(n*x) := by
  obtain ⟨h₁,h₂⟩ := recursion_layout hx hK
  have ht : threshold 1 (Q x) 64 ≤ n :=
    h₁.trans ((Nat.pow_le_pow_right (by decide) (by omega : h-x ≤ h)).trans hn)
  have hi : SparseIncidence n 1 (threshold 1 (Q x) 64) B F I (fun _ _ => 0) :=
    ⟨hs.size,by simpa only [one_mul] using hs.total,
      fun f => (Nat.mul_le_mul (hs.width f) h₁).trans hj,
      fun v => (Nat.mul_le_mul (hs.degree v) h₁).trans hj,fun _ _ _ _ => rfl⟩
  obtain ⟨b,L,hbox,hsize⟩ := layout I (by decide) ht (h₂.trans hn) hi
  obtain ⟨E,w,z,A,he,hw,hid⟩ := kernel_size (Q x) (R x)
  let S : Split (Q x) (R x) E := ⟨w,z,A,hw,hid⟩
  refine ⟨b,E,L,S,hbox,hsize,?_⟩
  have hx' : 0 < x := by omega
  have hd := (params_pos hx').2.2.1
  have he' : E*2^(64*x) ≤ 2*2^(Q x) := he ▸ sharp_tail (64*x) (D x) hd
  let T := Tag (Q x) 64 b E
  let u := 4*P x
  let q := n / D x
  have hm : 64 ≤ m x := by
    have : x < P x := Nat.lt_two_pow_self
    unfold m
    omega
  obtain ⟨hsel,htag⟩ := Alphabet.size_bounds hx
  have hsel' : 4*u*(64*2^x) ≤ 2^(8*x) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)).trans hsel
  have htag' : (Q x+1)*16*64*(u*2^x) ≤ 2^(64*x) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans htag
  have hnx : n ≤ n*x := Nat.le_mul_of_pos_right _ hx'
  have hO := (occ_card I).trans_le (hs.total.trans hnx)
  have hlow : (8*x)*q*(u*2) ≤ n*x := by
    rw [show (8*x)*q*(u*2) = q*D x*x by unfold u D; ring]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hy := selection_size hsel' hO hlow
  have hz : Fintype.card (Fin 64 → Label x → T)^u ≤ 2^(n*x) := by
    calc
      _ = Fintype.card (Fin 64 → T)^(u*2^x) := by
        simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
        congr 1
        ring
      _ ≤ 2^n := tag_size hbox he' htag'
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hnx
  have hv : 1^u ≤ 2^(n*x) := by rw [one_pow]; exact Nat.one_le_two_pow
  have hc := combine (p := P x) (base_size hx hK hn hu) hy hz hv
  calc
    _ = ((Q x*(n*R x+1))*(low (Occ I) (64*2^x) q).card*
          Fintype.card (Fin 64 → Label x → T)*1)^(P x) := by
      simp only [Alphabet.count, T, q, P, mul_one]
      ac_rfl
    _ ≤ _ := hc

end
end Thirteen.Recurse
