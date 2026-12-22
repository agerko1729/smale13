module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Rate
open scoped BigOperators

/-- An integral degree scale. The index x increases by one step at a time. -/
def index (b w x : ℕ) := 4^(x+b)*x^(2*w)
def start (b w x : ℕ) := 2^(2^(index b w x))

def gamma (w d : ℕ) : ℝ := Real.sqrt (Real.log (Real.log d)) /
    Real.log (Real.log (Real.log d))^w

theorem above (b w : ℕ) {x : ℕ} (hx : 1 ≤ x) : x < start b w x := by
  have h : 2^x ≤ index b w x := by
    calc
      _ ≤ 4^x := Nat.pow_le_pow_left (by decide) x
      _ ≤ 4^(x+b) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.lt_two_pow_self.trans_le h).trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)

theorem bracket {b w v d : ℕ} (hd : start b w v ≤ d) :
    ∃ x ≥ v, start b w x ≤ d ∧ d < start b w (x+1) := by
  have he : ∃ j : ℕ, d < start b w (v+j+1) := by
    exact ⟨d, lt_trans (by omega) (above b w (by omega))⟩
  let j := Nat.find he
  refine ⟨v+j,by omega,?_,Nat.find_spec he⟩
  by_cases hj : j = 0
  · simpa only [hj,add_zero] using hd
  have h : start b w (v+(j-1)+1) ≤ d :=
    le_of_not_gt (Nat.find_min he (by change j-1 < j; omega))
  rwa [show v+(j-1)+1 = v+j by omega] at h

private theorem logtwo : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have lo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at lo
  constructor <;> linarith

theorem logs (b w x : ℕ) :
    Real.log (Real.log (start b w x : ℝ)) = Real.log (Real.log 2)+ index b w x * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [start, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow, add_comm]


theorem log_range {b w x : ℕ} (hb : 1 ≤ b) (hx : 1 ≤ x) :
    (4:ℝ)^x ≤ Real.log (Real.log (start b w x : ℝ)) ∧
    Real.log (Real.log (start b w x : ℝ)) ≤ (index b w x : ℝ) := by
  rw [logs]
  obtain ⟨h₁,h₂⟩ := logtwo
  have h₃ : -(1:ℝ) ≤ Real.log (Real.log 2) := by
    have he : Real.log ((2:ℝ)⁻¹) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_inv] at he
    linarith
  have h₄ : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (by linarith) h₂
  have hi : (4:ℝ)^x*4 ≤ index b w x := by
    have h : 4^x*4 ≤ index b w x := by
      rw [← pow_succ]
      calc
        _ ≤ 4^(x+b) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast h
  have hp : (1:ℝ) ≤ 4^x := one_le_pow₀ (by norm_num)
  have ht : (0:ℝ) ≤ index b w x := Nat.cast_nonneg _
  constructor
  · have he := mul_le_mul_of_nonneg_left h₁ ht
    linarith
  · have he := mul_le_mul_of_nonneg_left h₂ ht
    linarith

private theorem loglog_mono {c d : ℕ} (hc : 1 < c) (hd : c ≤ d) :
    Real.log (Real.log (c : ℝ)) ≤ Real.log (Real.log (d : ℝ)) :=
  Real.log_le_log (Real.log_pos (by exact_mod_cast hc))
    (Real.log_le_log (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast hd))

theorem logloglog_lower {b w x d : ℕ} (hb : 1 ≤ b) (hx : 1 ≤ x) (hd : start b w x ≤ d) :
    (x:ℝ) ≤ Real.log (Real.log (Real.log d)) := by
  have hd' := (log_range (w := w) hb hx).1.trans (loglog_mono (lt_of_le_of_lt hx (above b w hx)) hd)
  have hf : (1:ℝ) ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logtwo.1]
  calc
    _ ≤ (x:ℝ)*Real.log 4 := le_mul_of_one_le_right (by positivity) hf
    _ = Real.log ((4:ℝ)^x) := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (by positivity) hd'

theorem gamma_le {a b w x d : ℕ} (hb : 1 ≤ b) (hx : 1 ≤ x) (ha : a ≤ x)
    (hl : start b w x ≤ d) (hu : d < start b w (x+1)) :
    gamma w d ≤ (2:ℝ)^(b+1+a+w)*2^(x-a) := by
  let z := Real.log (Real.log (Real.log d))
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hz : (x:ℝ) ≤ z := logloglog_lower hb hx hl
  have hz' : 0 < z := by linarith
  have hd : 1 < d := lt_of_lt_of_le (lt_of_le_of_lt hx (above b w hx)) hl
  have hi := (loglog_mono hd hu.le).trans (log_range (w := w) hb (by omega : 1 ≤ x+1)).2
  have he : (index b w (x+1):ℝ) = ((2:ℝ)^(x+1+b)*((x:ℝ)+1)^w)^2 := by
    unfold index
    push_cast
    rw [mul_pow,← pow_mul, ← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    ac_rfl
  rw [he] at hi
  unfold gamma
  apply (div_le_iff₀ (pow_pos hz' w)).mpr
  calc
    _ ≤ (2:ℝ)^(x+1+b)*((x:ℝ)+1)^w := (Real.sqrt_le_iff).mpr ⟨by positivity,hi⟩
    _ ≤ (2:ℝ)^(x+1+b)*(2*z)^w := by
      gcongr
      linarith
    _ = _ := by
      rw [mul_pow,← mul_assoc,← pow_add,← pow_add,
        show x+1+b+w = b+1+a+w+(x-a) by omega]

theorem at_degree {a b w v d : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v) (ha : a ≤ v)
    (hd : start b w v ≤ d) :
    ∃ x ≥ v, start b w x ≤ d ∧
      (d:ℝ)^(gamma w d / (2:ℝ)^(b+1+a+w)) ≤ (d:ℝ)^(2^(x-a):ℕ) := by
  obtain ⟨x,hx,h₁,h₂⟩ := bracket hd
  have hg := gamma_le hb (hv.trans hx) (ha.trans hx) h₁ h₂
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (hv.trans ((above b w hv).le.trans hd))
  refine ⟨x,hx,h₁,?_⟩
  rw [← Real.rpow_natCast (d:ℝ) (2^(x-a))]
  apply Real.rpow_le_rpow_of_exponent_le hd'
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_comm] using hg

end Thirteen.Rate
