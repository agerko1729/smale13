module

public import Thirteen.Cross.Bivariate
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators
open Polynomial

variable {A : Type} [CommRing A]

private def component (p q k : ℕ) : Polynomial ℝ :=
  X^(k+1)*C ((↑(k+1):ℝ)⁻¹)*R (k+1) (p+1)*R (k+1) (q+1)

private theorem component_map (u : Polynomial ℝ →+* A)
    {m p q : ℕ} (hp : p ≤ m) (hq : q ≤ m) (k : ℕ) :
    u (component p q k) = (k+1:A)*(u X)^(k+1)*(1-u X)^2 *
      (profile (u X) m k).coeff p * (profile (u X) m k).coeff q := by
  have hc : u (C ((↑(k+1):ℝ)⁻¹))*(k+1:A) = 1 := by
    have he : u (C (↑(k+1):ℝ)) = (k+1:A) := by simp
    rw [←he,←map_mul,←map_mul,inv_mul_cancel₀ (by positivity),map_one,map_one]
  unfold component
  rw [map_mul,map_mul,map_mul,map_pow,R_map u hp,R_map u hq]
  calc
    _ = (u (C ((↑(k+1):ℝ)⁻¹))*(k+1:A)) *
      ((k+1:A)*(u X)^(k+1)*(1-u X)^2 *
        (profile (u X) m k).coeff p * (profile (u X) m k).coeff q) := by ring
    _ = _ := by rw [hc,one_mul]

private theorem positive_indices (D p q : ℕ) :
    X^(D+1) ∣ (if p=q then C (↑(p+1):ℝ)*X^(p+1) else 0) -
      ∑ k : Fin D, component p q k.val := by
  let a : Polynomial ℝ := X^(D+1)
  let u := Ideal.Quotient.mk (Ideal.span {a})
  have uz (v : Polynomial ℝ) : u v = 0 ↔ a ∣ v :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have ht : (u X)^(D+1) = 0 := by
    rw [←map_pow]
    exact (uz _).mpr (dvd_refl _)
  let m := D+p+q
  have h := evaluate (m := m) ht (by unfold m; omega) p q
  have hp : p ≤ m := by unfold m; omega
  have hq : q ≤ m := by unfold m; omega
  apply (uz _).mp
  rw [map_sub,sub_eq_zero,Fin.sum_univ_eq_sum_range,map_sum]
  simp_rw [component_map u hp hq]
  rw [h]
  split <;> simp

/-- Orthogonality through any prescribed order, including both zero indices. -/
theorem R_orth (D q r : ℕ) :
    X^(D+1) ∣ (if q=r then C (q:ℝ)*X^q else 0) -
      ∑ k : Fin D, X^(k.val+1) * C ((↑(k.val+1) : ℝ)⁻¹) * R (k.val+1) q * R (k.val+1) r := by
  cases q with
  | zero => simp [R]
  | succ p =>
    cases r with
    | zero => simp [R]
    | succ q =>
      simpa only [Nat.succ_eq_add_one,Nat.add_right_cancel_iff,component]
        using positive_indices D p q

#print axioms R_orth

end Thirteen.Cross
