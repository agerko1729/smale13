module

public import Thirteen.Nest.Raise

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- A common denominator may be chosen large enough to make the
new leading coefficient arbitrarily small in the original coordinates. -/
theorem common_denominator {f : Polynomial ℝ} (hq : ∀ j, ∃ r : ℚ, f.coeff j = r) {D : ℕ}
    (hd : 1 < D) {P : ℝ → Prop} (hp : ∀ᶠ p in 𝓝 (0:ℝ), P p) :
    ∃ n : ℕ, 0 < n ∧ (∀ j < D, ∃ m : ℤ, (n:ℝ)*f.coeff j = m) ∧ P ((n:ℝ)⁻¹^(D-1)) := by
  have aux (k : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ j < k, ∃ m : ℤ, (n:ℝ)*f.coeff j = m := by
    induction k with
    | zero => exact ⟨1,Nat.zero_lt_one,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ k ih =>
      obtain ⟨n,hn,hf⟩ := ih
      obtain ⟨r,hr⟩ := hq k
      refine ⟨n*r.den,mul_pos hn r.den_pos,fun j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
      · refine ⟨n*r.num,?_⟩
        rw [hr,Rat.cast_def]
        push_cast
        field_simp
      · obtain ⟨m,hm⟩ := hf j hlt
        refine ⟨r.den*m,?_⟩
        push_cast
        rw [← hm]
        ring
  obtain ⟨n,hn,hf⟩ := aux D
  have hh : Tendsto (fun k : ℕ => (↑(n*k):ℝ)⁻¹) atTop (𝓝 0) := by
    have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h : Tendsto (fun k : ℕ => (n:ℝ)*(k:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hpos
    simpa only [Nat.cast_mul,Function.comp_def] using tendsto_inv_atTop_zero.comp h
  have hv := hh.pow (D-1)
  rw [zero_pow (by omega : D-1 ≠ 0)] at hv
  obtain ⟨k,hk,hp'⟩ := ((eventually_gt_atTop 0).and (hv.eventually hp)).exists
  refine ⟨n*k,mul_pos hn hk,fun j hj => ?_,hp'⟩
  obtain ⟨m,hm⟩ := hf j hj
  refine ⟨k*m,?_⟩
  push_cast
  rw [← hm]
  ring

open Polynomial

theorem normalized_flat {f : Polynomial ℝ} (hf : f.coeff 1 = 0) (μ w : ℝ) :
    (normalized f μ w).coeff 1 = 0 := by
  rw [normalized,coeff_C_mul,coeff_sub,comp_C_mul_X_coeff,hf]
  simp

theorem raised_coeff {f : Polynomial ℝ} {w : ℝ} {D j : ℕ} (hj : j ≠ D) :
    (raised f w D).coeff j = (w*(w⁻¹)^j)*f.coeff j := by
  simp [raised,coeff_X_pow,hj]
  ring

theorem raised_integer {f : Polynomial ℝ} {n D : ℕ} (hn : 0 < n) (hd : f.natDegree < D)
    (h0 : f.eval 0 = 0) (h1 : f.coeff 1 = 0)
    (hc : ∀ j < D, ∃ m : ℤ, (n:ℝ)*f.coeff j = m) :
    ∀ j, ∃ m : ℤ, (raised f (n:ℝ)⁻¹ D).coeff j = m := by
  have hh : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hm,hD,hz⟩ := raised_data hd h0 (inv_pos.mpr hh)
  intro j
  rcases lt_trichotomy j D with hlt | he | hgt
  · rw [raised_coeff hlt.ne,inv_inv]
    rcases j with _ | _ | j
    · exact ⟨0,by simp [coeff_zero_eq_eval_zero,h0]⟩
    · exact ⟨0,by simp [h1]⟩
    · obtain ⟨m,hm'⟩ := hc (j+2) hlt
      refine ⟨(n:ℤ)^j*m,?_⟩
      push_cast
      rw [← hm',pow_succ,pow_succ]
      field_simp
  · refine ⟨1,?_⟩
    rw [he,Int.cast_one]
    simpa only [Monic,leadingCoeff,hD] using hm
  · exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt (hD.trans_lt hgt),Int.cast_zero]⟩

end Thirteen.Classic
