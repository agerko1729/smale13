module

public import Thirteen.Boson.Ratios
public import Thirteen.Boson.Count
public import Thirteen.Boson.Embed
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

noncomputable section
namespace Thirteen.Boson
open scoped BigOperators
section


theorem card (m : ℕ) :
    Fintype.card (Nat.Partition m) ≤ 2^(6*(m.sqrt+1)) := by
  let r := m.sqrt + 1
  have hr : 0 < r := by unfold r; omega
  have hm : m ≤ r*r := Nat.le_of_lt (Nat.lt_succ_sqrt m)
  have h2 : (0:ℝ) < 2*r := by positivity
  let x := geometric (2*(r:ℝ))
  have hx : 0 < x := geometric_pos h2
  have hl : (1/4:ℝ)^r ≤ x^m := by
    calc
      _ ≤ (x^r)^r := pow_le_pow_left₀ (by norm_num) (geometric_lower r hr) _
      _ = x^(r*r) := (pow_mul ..).symm
      _ ≤ _ := pow_le_pow_of_le_one hx.le (geometric_le_one h2) hm
  have hu : (Fintype.card (Nat.Partition m) : ℝ) * (1/4:ℝ)^r ≤ (4:ℝ)^(2*r) := by
    calc
      _ ≤ Fintype.card (Nat.Partition m) * x^m := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := count_le m x hx.le
      _ ≤ normal (2*r) m := by
        apply Finset.prod_le_prod₀
        · intro i _; positivity
        intro i _
        simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
          geometric_ratio h2 (i.val+1) (m+1) (by omega)
      _ ≤ _ := normal_le _ _
  have hb : (Fintype.card (Nat.Partition m):ℝ) ≤ (2:ℝ)^(6*r) := by
    rw [one_div,inv_pow,←div_eq_mul_inv, div_le_iff₀ (by positivity)] at hu
    calc
      _ ≤ _ := hu
      _ = _ := by rw [show (4:ℝ)=2^2 by norm_num, ←pow_mul,←pow_mul,←pow_add]; congr 1; omega
  exact_mod_cast hb

variable {I : Type*} [Fintype I] (m : I → ℕ)

theorem sum_sqrt_le :
    (∑ i, (m i).sqrt) ≤ Nat.sqrt (Fintype.card I * ∑ i, m i) := by
  apply Nat.le_sqrt.mpr
  have hh (i j : I) : 2*(m i).sqrt*(m j).sqrt ≤ m i + m j := by
    have hi := Nat.sqrt_le (m i)
    have hj := Nat.sqrt_le (m j)
    have hx : (2:ℤ)*(m i).sqrt*(m j).sqrt ≤ ((m i).sqrt:ℤ)^2+((m j).sqrt:ℤ)^2 := by
      nlinarith [sq_nonneg (((m i).sqrt:ℤ) - (m j).sqrt)]
    have h : 2*(m i).sqrt*(m j).sqrt ≤ (m i).sqrt^2 + (m j).sqrt^2 := by exact_mod_cast hx
    nlinarith only [hi,hj,h]
  have hs : (∑ i, ∑ j, 2*(m i).sqrt*(m j).sqrt) ≤ ∑ i, ∑ j, (m i + m j) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => hh i j)
  simp only [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,Finset.card_univ] at hs
  nlinarith only [hs]

theorem product_card [DecidableEq I] :
    Fintype.card ((i : I) → Nat.Partition (m i)) ≤
      2^(6*(Fintype.card I + Nat.sqrt (Fintype.card I * ∑ i, m i))) := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ i : I, 2^(6*((m i).sqrt+1)) := Finset.prod_le_prod (fun i _ => card (m i))
    _ = 2^(6*(Fintype.card I + ∑ i : I, (m i).sqrt)) := by
      rw [Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,Finset.sum_add_distrib]
      simp [add_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_sqrt_le m) _))

end
end Thirteen.Boson
