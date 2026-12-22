module

public import Thirteen.Cross.Jets
public import Thirteen.Cross.Generating

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators
open Polynomial

variable {A : Type} [CommRing A]

private abbrev Left : Polynomial A →+* Polynomial (Polynomial A) := C
private abbrev Right : Polynomial A →+* Polynomial (Polynomial A) := mapRingHom C
private abbrev Both : A →+* Polynomial (Polynomial A) := C.comp C

private theorem right_C (t : A) : Right (C t) = Both t := by
  change (C t).map C = C (C t)
  exact map_C _

private theorem tile_coeff (u : A) (H J : Polynomial A) (p q : ℕ) :
    ((Both u * Left H * Right J).coeff q).coeff p = u * H.coeff p * J.coeff q := by
  change ((C (C u) * C H * J.map C).coeff q).coeff p = _
  rw [← map_mul,coeff_C_mul, coeff_map,coeff_mul_C,coeff_C_mul]

private theorem tile {D m : ℕ} {t : A} (ht : t^(D+1) = 0) (hm : D ≤ m) :
    ∑ k ∈ Finset.range D, Both ((k+1:A)*t^(k+1)*(1-t)^2) *
      Left (profile t m k) * Right (profile t m k) =
    ∑ k ∈ Finset.range D, Both ((k+1:A)*t^(k+1)) * Left (X^k) * Right (X^k) := by
  have ht' : t^(m+1) = 0 := by
    rw [show m+1 = D+1+(m-D) by omega,pow_add,ht,zero_mul]
  have hb : (Both t)^(D+1) = 0 := by rw [←map_pow,ht,map_zero]
  have h : (1-C t*X)*geo t m = 1 := by
    rw [geo_mul,mul_pow,←map_pow,ht',map_zero,zero_mul,sub_zero]
  have hL : (1-Both t*Left X)*Left (geo t m) = 1 := by
    have hh := congrArg Left h
    simp only [map_mul,map_sub,map_one] at hh
    exact hh
  have hR : (1-Both t*Right X)*Right (geo t m) = 1 := by
    have hh := congrArg Right h
    simpa only [map_mul,map_sub,map_one,right_C] using hh
  simpa only [profile,map_mul,map_pow,map_one,map_sub,map_natCast,map_add] using
    generate hb hL hR

/-- Extract the coefficient of z^p w^q in the nilpotent generating identity. -/
theorem evaluate {D m : ℕ} {t : A} (ht : t^(D+1) = 0) (hm : D ≤ m) (p q : ℕ) :
    ∑ k ∈ Finset.range D, (k+1:A)*t^(k+1)*(1-t)^2 *
      (profile t m k).coeff p * (profile t m k).coeff q =
      if p=q then (p+1:A)*t^(p+1) else 0 := by
  have h := congrArg (fun P : Polynomial (Polynomial A) => (P.coeff q).coeff p) (tile ht hm)
  simp only [finsetSum_coeff,tile_coeff,coeff_X_pow] at h
  rw [h]
  by_cases hp : p < D
  · rw [Finset.sum_eq_single p]
    · by_cases he : p=q
      · simp [he]
      · simp [he, Ne.symm he]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp [hp]
  · have h₀ : t^(p+1) = 0 := by
      rw [show p+1 = D+1+(p-D) by omega,pow_add,ht,zero_mul]
    rw [h₀,mul_zero,ite_self]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hn : p ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [hn]

end Thirteen.Cross
