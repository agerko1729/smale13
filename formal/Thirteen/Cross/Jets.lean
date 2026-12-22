module

public import Thirteen.Cross.Values

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

theorem geo_map (u : A →+* B) (t : A) (m : ℕ) : (geo t m).map u = geo (u t) m := by
  ext p
  by_cases h : p ≤ m <;> simp [geo_coeff,h]

theorem profile_map (u : A →+* B) (t : A) (m k : ℕ) :
    (profile t m k).map u = profile (u t) m k := by
  simp [profile,geo_map]

private def Agree (n : ℕ) (H J : Polynomial A) : Prop := ∀ i ≤ n, H.coeff i = J.coeff i

private theorem Agree.mul {n : ℕ} {H J U V : Polynomial A}
    (a : Agree n H J) (b : Agree n U V) : Agree n (H*U) (J*V) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [a _ (by omega), b _ (by omega)]

private theorem Agree.pow {n : ℕ} {H J : Polynomial A}
    (a : Agree n H J) (k : ℕ) : Agree n (H^k) (J^k) := by
  induction k with
  | zero => exact fun _ _ => by rw [pow_zero,pow_zero]
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem profile_stable (t : A) {m p : ℕ} (h : p ≤ m) (k : ℕ) :
    (profile t p k).coeff p = (profile t m k).coeff p := by
  have a : Agree p (geo t p) (geo t m) := fun i hi => by simp [geo_coeff,hi,hi.trans h]
  have b : Agree p ((1-X : Polynomial A)^k) ((1-X)^k) := fun _ _ => rfl
  exact (b.mul (a.pow _)) p le_rfl

theorem R_map (u : Polynomial ℝ →+* A) {m p : ℕ} (h : p ≤ m) (k : ℕ) :
    u (R (k+1) (p+1)) = (k+1:A)*(1-u X)*(profile (u X) m k).coeff p := by
  rw [R,map_mul,map_mul,map_sub,map_one,←coeff_map,profile_map,profile_stable _ h]
  simp

theorem geo_mul (t : A) (m : ℕ) :
    (1-C t*X)*geo t m = 1-(C t*X)^(m+1) := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    have he : geo t (m+1) = geo t m + (C t*X)^(m+1) := by
      unfold geo
      rw [Finset.sum_range_succ,mul_pow,map_pow]
    rw [he,mul_add,ih,pow_succ _ (m+1)]
    ring

end Thirteen.Cross
