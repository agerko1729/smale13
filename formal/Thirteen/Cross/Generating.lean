module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

variable {A : Type} [CommRing A]

def series (u : A) (D : ℕ) : A := ∑ k ∈ Finset.range D, (k+1:A)*u^k

theorem series_id (u : A) (D : ℕ) :
    (1-u)^2*series u D = 1-((D+1:A)-D*u)*u^D := by
  induction D with
  | zero => simp [series]
  | succ D ih =>
    rw [show series u (D+1) = series u D + (D+1:A)*u^D from Finset.sum_range_succ _ _,
      mul_add,ih,pow_succ u,Nat.cast_add,Nat.cast_one]
    ring

theorem series_nil (t v : A) {D : ℕ} (ht : t^(D+1) = 0) :
    (1-t*v)^2*(t*series (t*v) D) = t := by
  have h : t*(t*v)^D = 0 := by rw [mul_pow,←mul_assoc,←pow_succ',ht,zero_mul]
  rw [mul_left_comm,series_id,mul_sub,mul_one,mul_left_comm t,h,mul_zero,sub_zero]

/-- The bivariate kernel at any nilpotent parameter, in a commutative ring. -/
theorem generate {D : ℕ} {t z w K L : A} (ht : t^(D+1) = 0)
    (hK : (1-t*z)*K = 1) (hL : (1-t*w)*L = 1) :
    ∑ k ∈ Finset.range D,
      (k+1:A)*t^(k+1)*(1-t)^2*((1-z)^k*K^(k+2))*((1-w)^k*L^(k+2)) =
    ∑ k ∈ Finset.range D, (k+1:A)*t^(k+1)*z^k*w^k := by
  let v := (1-z)*(1-w)*K*L
  let a := (1-t)*K*L
  have he : 1-t*v = (1-t*(z*w))*a := by
    calc
      _ = ((1-t*z)*K)*((1-t*w)*L) - t*v := by rw [hK,hL,one_mul]
      _ = _ := by dsimp [a,v]; ring
  have hs : (1-t*(z*w))^2 * (a^2 * (t*series (t*v) D)) = t := by
    rw [←mul_assoc,←mul_pow,←he,series_nil t v ht]
  have hx : (t*(z*w))^(D+1) = 0 := by rw [mul_pow,ht,zero_mul]
  have hi : (1-t*(z*w))^2 * series (t*(z*w)) (D+1) = 1 := by
    rw [series_id,hx,mul_zero,sub_zero]
  have hc : a^2*(t*series (t*v) D) = t*series (t*(z*w)) D := by
    have hy := hs.trans (series_nil t (z*w) ht).symm
    have h := congrArg (fun v => series (t*(z*w)) (D+1)*v) hy
    rw [mul_comm] at hi
    simp only [←mul_assoc] at hi
    simpa only [←mul_assoc,hi,one_mul] using h
  calc
    _ = a^2*(t*series (t*v) D) := by
      unfold series
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold a v
      simp only [mul_pow,pow_add,pow_one]
      ring
    _ = t*series (t*(z*w)) D := hc
    _ = _ := by
      unfold series
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow,mul_pow,pow_succ]
      ring

end Thirteen.Cross
