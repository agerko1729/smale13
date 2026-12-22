module

public import Thirteen.Tree.Scale
public import Thirteen.Sums.Large

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

open Sums (bits radix graph_scale bracket_bits mesh_slope)
open Recurse (Computed)

def grid (z : ℝ) (M : ℕ) (b : ℝ) : Prop := ∃ a : ℕ, a < M ∧ b = z*a

theorem computed_mono {Z W : ℝ → Prop} {r k : ℕ} {f : ℝ → ℝ} (h : Computed Z r k f)
    (hw : ∀ b, Z b → W b) : Computed W r k f := by
  induction h with
  | leaf c d hd => exact .leaf c d (fun i => hw _ (hd i))
  | node f h ih => exact .node f ih
  | scale h c ih => exact .scale ih c
  | mono h hle ih => exact .mono ih hle

theorem network_range {x h : ℕ} (hx : 16 ≤ x) (hK : K x ≤ h) :
    let N := Alphabet.budget (radix h) x
    2^(2*h) ≤ N ∧ N*x ≤ 2^(6*h) := by
  have hwide := large_K x
  have hh : x ≤ h := by omega
  have hN := (Alphabet.budget_range (by omega : 0 < x) hh).2.2
  constructor
  · have hrad : 2^h ≤ radix h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [two_mul,pow_add]
    unfold Alphabet.budget
    exact (((Nat.mul_le_mul hrad hrad).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 12))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · have hbig : 800 ≤ 2^(2*h) :=
      (by decide : 800 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ 100*bits h := hN
      _ = 800*16^h := by unfold bits; ring
      _ ≤ 2^(2*h)*16^h := Nat.mul_le_mul_right _ hbig
      _ = _ := by rw [show 16 = (2:ℕ)^4 by decide,← pow_mul,← pow_add]; congr 1; omega

def Network (x : ℕ) : Prop :=
  ∀ h : ℕ, K x ≤ h → ∃ k : ℕ, 0 < k ∧ k^(2^x) ≤ 2^(4*Alphabet.budget (radix h) x*x) ∧
    Computed (grid (2*Graph.temperature (radix h)) (2^(2*Graph.budget (radix h)))) x k
      (weighted (Graph.Wire (radix h)) (Fin (radix h)) Graph.table Graph.coeff Graph.rate)

theorem mesh {x p B : ℕ} (hx : 16 ≤ x) (hcost : 6400*(p+1) ≤ 2^x)
    (hB : 2^(bits (K x)) ≤ B) (hn : Network x) :
    ∃ k R : ℕ, 0 < k ∧ k ≤ B ∧ B^p ≤ R ∧ ∃ z : ℝ, 0 < z ∧ ∃ f : ℝ → ℝ,
      Computed (grid z (B^(3200*(p+1)))) x k f ∧ Alternates (R := R) (fun i => f i.val) := by
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hg : B ≤ B^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h,hK,hlo,hhi⟩ := bracket_bits (K x) (B^(p+1)) (hB.trans hg)
  obtain ⟨_,_,_,ha⟩ := graph_scale 0 h (by omega)
  have hx' : 0 < x := by omega

  have hh : x ≤ h := by have := large_K x; omega
  obtain ⟨_,hgN,hN⟩ := Alphabet.budget_range hx' hh
  let L := 2 * Graph.temperature (radix h)
  let N := Alphabet.budget (radix h) x*x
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

  obtain ⟨k,hk,hsize,hf⟩ := hn h hK.le
  have hbig : k^(6400*(p+1)) ≤ B^(6400*(p+1)) :=
    calc
      _ ≤ k^(2^x) := Nat.pow_le_pow_right hk hcost
      _ ≤ 2^(4*N) := hsize.trans_eq (by unfold N; rw [mul_assoc])
      _ = (2^N)^4 := by rw [mul_comm,pow_mul]
      _ ≤ (B^(1600*(p+1)))^4 := Nat.pow_le_pow_left hexp _
      _ = _ := by rw [← pow_mul,show 1600*(p+1)*4 = 6400*(p+1) by omega]
  have hsz := (Nat.pow_le_pow_iff_left (by omega : 6400*(p+1) ≠ 0)).mp hbig
  have hR : B^p ≤ 2^(bits h)-1 := by
    have ht' : B^p ≤ B^(p+1) := Nat.pow_le_pow_right hpos (by omega)
    omega
  have hbnd : 2^(2*Graph.budget (radix h)) ≤ 2^(2*N) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hgN)

  refine ⟨k,_,hk,hsz,hR,L,hL,_,computed_mono hf ?_,ha⟩
  rintro b ⟨v,hv,hb⟩
  exact ⟨v,hv.trans_le (hbnd.trans hexp'),hb⟩

end Thirteen.Tree
