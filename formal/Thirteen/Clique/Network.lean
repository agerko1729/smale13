module

public import Thirteen.Clique.Realize
public import Thirteen.Boson.Scale
public import Thirteen.Assign.Main

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


open Sums (bits radix graph_scale bracket_bits)
open Thirteen.Tree (grid)
open Boson (K cost)

def minimum (x : ℕ) := 64*4^x

theorem large_min (x : ℕ) : 64*(x+1) ≤ minimum x :=
  Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) x))

theorem network (hc : Available) {x h : ℕ} (hx : 40 ≤ x) (hh : minimum x ≤ h) :
    let j := 2*x
    let r := radix h
    let n := Graph.budget r
    ∃ k : ℕ, k*2^x ≤ 2^20*n ∧ Formula (grid (2*Graph.temperature r) (2^(2*n))) (order j) k
      (weighted (Graph.Wire r) (Fin r) Graph.table Graph.coeff Graph.rate) := by
  let j := 2*x
  let r := radix h
  let n := Graph.budget r
  let w := Assign.weights n (K j)
  let W := energy w
  have hu : (K j)^8 ≤ 2^h := Boson.K8 hh
  have hk : 1 ≤ K j := (by decide : 1 ≤ 2).trans (Boson.K_ge _)
  have hl := large_min x
  have hh' : 4 ≤ h := by omega
  obtain ⟨T,ht,hT⟩ := Assign.graph hh' hk hu
  have he := Assign.graph_energy hh' hk hu
  obtain ⟨ha,hb,_,_⟩ := graph_scale 0 h (by omega)
  have hlo : 2^h ≤ n := by
    exact ((Nat.pow_le_pow_left (by decide : 2 ≤ 16) h).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))).trans ha
  have hhi : n ≤ 2^(6*h) := by
    have hv : 800 ≤ 2^(2*h) :=
      (by decide : 800 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ 100*bits h := hb
      _ = 800*16^h := by unfold bits; ring
      _ ≤ 2^(2*h)*16^h := Nat.mul_le_mul_right _ hv
      _ = _ := by rw [show 16 = (2:ℕ)^4 by decide,←pow_mul,←pow_add]; congr 1; omega
  obtain ⟨hH,hcost⟩ := Boson.cost_scale hx hh hlo hhi he
  have hgood : Good (grid (2*Graph.temperature r) (2^(2*n))) w T 1 (32*n/K j+1) :=
    fun i z => Formula.leaf (hT i z)
  have hf := contract hc hH j (Fintype.card_fin _) (by simp : Even (Fintype.card Bool))
    (le_refl W) (by decide) hgood
  have hm : mass (Fin (K j)) Bool = 2*(K j)^2 := by
    simp only [mass,Fintype.card_fin,Fintype.card_bool]
    ring
  rw [hm,ht,mul_one] at hf
  exact ⟨_,hcost,hf⟩


theorem mesh (hc : Available) {x p B : ℕ} (hx : 40 ≤ x) (hcost : 2^20*1600*(p+1) ≤ 2^x)
    (hB : 2^(bits (minimum x)) ≤ B) :
    ∃ k R : ℕ, 2^k ≤ B ∧ B^p ≤ R ∧ ∃ z : ℝ, 0 < z ∧ ∃ f : ℝ → ℝ,
      Formula (grid z (B^(3200*(p+1)))) (order (2*x)) k f ∧
        Alternates (R := R) (fun i => f i.val) := by
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hg : B ≤ B^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h,hK,hlo,hhi⟩ := bracket_bits (minimum x) (B^(p+1)) (hB.trans hg)
  obtain ⟨_,hN,_,ha⟩ := graph_scale 0 h (by omega)
  let L := 2 * Graph.temperature (radix h)
  let N := Graph.budget (radix h)
  have hL : 0 < L := by
    have := Fintype.card_pos (α := Graph.Wire (radix h) → Bool)
    unfold L Graph.temperature
    positivity
  have hexp : 2^N ≤ B^(1600*(p+1)) := by
    calc
      _ ≤ 2^(100 * bits h) := Nat.pow_le_pow_right (by decide) hN
      _ = (2^(bits h))^100 := by rw [mul_comm,pow_mul]
      _ ≤ ((B^(p+1))^16)^100 := Nat.pow_le_pow_left hhi 100
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (p+1)]
  have hexp' : 2^(2*N) ≤ B^(3200*(p+1)) := by
    rw [two_mul,pow_add,show 3200*(p+1) = 1600*(p+1)+1600*(p+1) by omega,pow_add]
    exact Nat.mul_le_mul hexp hexp

  obtain ⟨k,hsize,hf⟩ := network hc hx hK.le
  let i := 2^20*1600*(p+1)
  have hbig : (2^k)^i ≤ B^i := by
    calc
      _ = 2^(k*i) := (pow_mul ..).symm
      _ ≤ 2^(2^20*N) := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hcost).trans hsize)
      _ = (2^N)^(2^20) := by rw [mul_comm,pow_mul]
      _ ≤ (B^(1600*(p+1)))^(2^20) := Nat.pow_le_pow_left hexp _
      _ = _ := by rw [←pow_mul, mul_comm (1600*(p+1)), ←mul_assoc]
  have hsz := (Nat.pow_le_pow_iff_left (by unfold i; positivity : i ≠ 0)).mp hbig
  have hR : B^p ≤ 2^(bits h)-1 := by
    have ht' : B^p ≤ B^(p+1) := Nat.pow_le_pow_right hpos (by omega)
    omega
  refine ⟨k,_,hsz,hR,L,hL,_,hf.widen ?_,ha⟩
  rintro b ⟨v,hv,hb⟩
  exact ⟨v,hv.trans_le hexp',hb⟩

end Thirteen.Clique
