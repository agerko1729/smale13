module

public import Thirteen.Tree.Scale
public import Thirteen.Sums.Rate

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

def gamma (d : ℕ) : ℝ := Real.sqrt (Real.log (Real.log (d : ℝ)) /
    Real.log (Real.log (Real.log (d : ℝ))))

theorem start_lo {x : ℕ} (hx : 1 ≤ x) : Rate.start 15 0 x ≤ start x := by
  unfold Rate.start Rate.index start
  simp only [mul_zero,pow_zero,mul_one]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ hx))

theorem above {x : ℕ} (hx : 1 ≤ x) : x < start x :=
  (Rate.above 15 0 hx).trans_le (start_lo hx)

theorem bracket {v d : ℕ} (hd : start v ≤ d) :
    ∃ x ≥ v, start x ≤ d ∧ d < start (x+1) := by
  have he : ∃ j : ℕ, d < start (v+j+1) := by
    exact ⟨d, lt_trans (by omega) (above (by omega))⟩
  let j := Nat.find he
  refine ⟨v+j,by omega,?_,Nat.find_spec he⟩
  by_cases hj : j = 0
  · simpa only [hj,add_zero] using hd
  have h : start (v+(j-1)+1) ≤ d :=
    le_of_not_gt (Nat.find_min he (by change j-1 < j; omega))
  rwa [show v+(j-1)+1 = v+j by omega] at h

theorem logs_upper (x : ℕ) :
    Real.log (Real.log (start x : ℝ)) ≤ (4:ℝ)^(x+15)*x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [start,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  have hk : (0:ℝ) ≤ 4^(x+15)*x := by positivity
  linarith only [Real.log_nonpos hl.le hu,mul_le_mul_of_nonneg_left hu hk]

theorem gamma_le {x d : ℕ} (hx : 16 ≤ x) (hl : start x ≤ d) (hu : d < start (x+1)) :
    gamma d ≤ (2:ℝ)^33*2^(x-16) := by
  let z := Real.log (Real.log (Real.log d))
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hz : (x:ℝ) ≤ z := Rate.logloglog_lower (by decide : 1 ≤ 15) (by omega)
    ((start_lo (by omega)).trans hl)
  have hz' : 0 < z := by linarith
  have hd : 1 < d := lt_of_lt_of_le (lt_of_le_of_lt (by omega : 1 ≤ x) (above (by omega))) hl
  have hi : Real.log (Real.log (d:ℝ)) ≤ Real.log (Real.log (start (x+1):ℝ)) :=
    Real.log_le_log (Real.log_pos (by exact_mod_cast hd))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hu.le))
  unfold gamma
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(div_le_iff₀ hz').mpr ?_⟩
  calc
    _ ≤ (4:ℝ)^(x+1+15)*((x+1:ℕ):ℝ) := hi.trans (logs_upper (x+1))
    _ ≤ (4:ℝ)^(x+1+15)*(4*z) :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← pow_succ,← pow_add,show 33+(x-16) = x+1+15+1 by omega,
        show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,mul_comm 2]

theorem at_degree {v d : ℕ} (hv : 16 ≤ v) (hd : start v ≤ d) :
    ∃ x ≥ v, start x ≤ d ∧ (d:ℝ)^(gamma d / (2:ℝ)^33) ≤ (d:ℝ)^(power x) := by
  obtain ⟨x,hx,h₁,h₂⟩ := bracket hd
  have hg := gamma_le (hv.trans hx) h₁ h₂
  have hd' : (1:ℝ) ≤ d := by
    have hh := above (by omega : 1 ≤ v)
    exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨x,hx,h₁,?_⟩
  rw [← Real.rpow_natCast (d:ℝ) (power x)]
  apply Real.rpow_le_rpow_of_exponent_le hd'
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [power,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using hg

end Thirteen.Tree
