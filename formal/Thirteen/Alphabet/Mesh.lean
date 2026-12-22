module

public import Thirteen.Alphabet.Blocks
public import Thirteen.Alphabet.Contract

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section

open Contraction (threshold)
open Sums (bits radix graph_scale bracket_bits mesh_slope)

theorem range {x h N : ℕ} (hx : 10 ≤ x) (hK : K x ≤ h)
    (hl : bits h ≤ N) (hu : N ≤ 100 * bits h) :
    2^(K x) ≤ N ∧ 80*h^2 ≤ N ∧ N ≤ 2^(6*h) := by
  have hQ := (params_pos (by omega : 0 < x)).2.2.2.2.1
  have hle : x ≤ K x := by
    exact (by omega : x ≤ 100*x).trans (Nat.le_mul_of_pos_right _ hQ)
  have hh : 10 ≤ h := by omega
  have he : 16^h = (2^h)^4 := by
    change (2^4)^h = _
    rw [← pow_mul,← pow_mul,mul_comm]
  have ho : h^4 ≤ 16^h := he ▸ Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
  have hj : 2^(K x) ≤ bits h :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hK).trans <|
      (Nat.pow_le_pow_left (by decide : 2 ≤ 16) h).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨hj.trans hl, ?_, hu.trans ?_⟩
  · calc
      _ ≤ (8*h^2)*h^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 8*h^4 := by ring
      _ ≤ bits h := Nat.mul_le_mul_left _ ho
      _ ≤ N := hl
  · have hp : 800 ≤ 2^(2*h) :=
      (by decide : 800 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ = 800 * 16^h := by unfold bits; ring
      _ ≤ 2^(2*h) * 16^h := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [he,← pow_mul,← pow_add]; congr 1; omega

theorem mesh {x p B : ℕ} (hx : 10 ≤ x) (hcost : 1600*(p+1) ≤ P x)
    (hB : 2^(bits (K x)) ≤ B) :
    ∃ k t R : ℕ, 0 < k ∧ 0 < t ∧ k*4^(m x)*t ≤ B ∧ B^p ≤ R ∧
      ∃ z : ℝ, 0 < z ∧ ∃ c : Fin k → Fin (m x) → Fin t → ℝ,
      ∃ a : Fin k → Fin (m x) → Fin t → ℕ, (∀ i j l, a i j l < B^(3200*(p+1))) ∧
        Alternates (R := R) (fun i => SPS k (m x) t c (fun u v w => z * a u v w) (i.val : ℝ)) := by
  have hpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hg : B ≤ B^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h,hK,hlo,hhi⟩ := bracket_bits (K x) (B^(p+1)) (hB.trans hg)
  obtain ⟨hnN,_,_,ha⟩ := graph_scale 0 h (by omega)
  have hx' : 0 < x := by omega
  have hh : x ≤ h := by
    have hQ := (params_pos hx').2.2.2.2.1
    exact ((by omega : x ≤ 100*x).trans (Nat.le_mul_of_pos_right _ hQ)).trans hK.le
  obtain ⟨hr,hgN,hN⟩ := budget_range hx' hh
  obtain ⟨_,hβ,hγ⟩ := range hx hK.le (hnN.trans hgN) hN
  have hα : 2^(K x) ≤ budget (radix h) x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : K x ≤ h+1)).trans hr
  have hJ : threshold 1 (Q x) (m x) ≤ radix h :=
    (layout_size hx).1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hI := sparse x hJ
  let L := 2 * Graph.temperature (radix h)
  let N := budget (radix h) x*x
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
  let Z := fun s : ℝ => ∃ a : ℕ, a < 2^(2*Graph.budget (radix h)) ∧ s = L*a
  obtain ⟨k,t,hk,ht,hd,c,b,he,hEq⟩ := contract hx hK.le hα hβ hγ
    (pack (radix h) x hx') _ _ hI (local_table hx') Graph.coeff Graph.rate Z
    ⟨0,by positivity,by simp⟩ (mesh_slope _ (by unfold radix; positivity))
  have hbig : (k*4^(m x)*t)^(1600*(p+1)) ≤ B^(1600*(p+1)) :=
    (Nat.pow_le_pow_right (by positivity) hcost).trans (hd.trans hexp)
  have hsz := (Nat.pow_le_pow_iff_left (by omega : 1600*(p+1) ≠ 0)).mp hbig
  have hR : B^p ≤ 2^(bits h)-1 := by
    have ht' : B^p ≤ B^(p+1) := Nat.pow_le_pow_right hpos (by omega)
    omega
  choose a hmax hr using he
  rw [hEq, show b = (fun i j l => L * a i j l) from funext fun i => funext fun j =>
    funext fun l => hr i j l] at ha
  have hbnd : 2^(2*Graph.budget (radix h)) ≤ 2^(2*N) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hgN)
  exact ⟨k,t,_,hk,ht,hsz,hR,L,hL,c,a,fun i j l =>
    (hmax i j l).trans_le (hbnd.trans hexp'),ha⟩


end
end Thirteen.Alphabet
