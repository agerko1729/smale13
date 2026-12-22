module

public import Thirteen.Gaussian.Product
public import Thirteen.Gaussian.Statement
public import Thirteen.Gaussian.Network

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Graph (Wire place total decode total_square)
open Polynomial (C X monomial C_mul_X_pow_eq_monomial)

variable {V : Type} [Fintype V] (a b : V → ℕ)

theorem total_le (x : V → Bool) : total b x ≤ ∑ v, b v :=
  Finset.sum_le_sum fun v _ => by cases x v <;> simp

theorem full_monomial (x : V → Bool) :
    full a b x = monomial (total a x) ((-1)^total a x*4^((∑ v, b v)-total b x)) := by
  have hc (v : V) : charge a b v (x v) =
      (-1)^(if x v then a v else 0)*4^(if x v then 0 else b v) := by
    cases x v <;> simp [charge]
  have hs : (∑ v, if x v then 0 else b v) = (∑ v, b v)-total b x := by
    apply Nat.eq_sub_of_add_eq
    rw [total,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    cases x v <;> simp
  simp only [full, hc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs,
    C_mul_X_pow_eq_monomial, total]

variable {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
include hm hm'

theorem total_max : (limit r-1)^2 ≤ ∑ v : Wire r, place true v := by
  have hpos : 0 < limit r := by unfold limit; positivity
  let z : Fin (limit r) := ⟨limit r-1,by omega⟩
  let u := (encoding hm hm').symm z
  have he : number u.1 = limit r-1 := congrArg Fin.val ((encoding hm hm').apply_symm_apply z)
  rw [← he,number,← total_square hm hm' u.2.good]
  exact total_le (place true) u.1

theorem weight_eq : ∃ d : ℕ, 0 < d ∧ weightSum (place false) (place true) (@check r) =
    C (d:ℤ) * polynomial ((r*r)*((r*r)/2)) := by
  classical
  let d := 4^((∑ v : Wire r, place true v) - (limit r-1)^2)
  refine ⟨d,by unfold d; positivity,?_⟩
  have hy (x : Wire r → Bool) : (∏ f, check f x) = if Admissible (decode x) then 1 else 0 := by
    split_ifs with h
    · simp [check,h _]
    · obtain ⟨a,ha⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [check,ha])
  have hh (x : Accepted r) :
      full (place false) (place true) x.1 = C (d:ℤ) *
          monomial (number x.1) ((-1)^number x.1 * 4^((limit r-1)^2-(number x.1)^2)) := by
    have hi := number_small hm x
    have he := total_max hm hm'
    have hj : (number x.1)^2 ≤ (limit r-1)^2 := Nat.pow_le_pow_left (by omega) _
    rw [full_monomial,total_square hm hm' x.2.good,Polynomial.C_mul_monomial]
    change monomial (number x.1) _ = _
    unfold d
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_left_comm (4^_:ℤ), ← pow_add,
      Nat.sub_add_sub_cancel he hj]
  simp only [weightSum,hy,apply_ite C,map_one,map_zero,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x => Admissible (decode x)) _ (fun _ => by simp) _]
  simp only [polynomial, Finset.mul_sum]
  exact Fintype.sum_equiv (encoding hm hm') _ _ hh

end
end Thirteen.Gaussian
