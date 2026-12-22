module

public import Thirteen.Classic.Statement
public import Thirteen.Classic.Basic
public import Sextic.Orbit.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Hilbert16
open scoped NNReal

open Polynomial

/-- Normalize by a central inversion, a homothety, and a positive change of time. -/
def normalized (F : Polynomial ℝ) (μ w : ℝ) : Polynomial ℝ :=
  C (-(w*Real.sqrt μ)⁻¹) * (F.comp (C (-w) * X) - C (F.eval 0))

theorem normalized_eval (F : Polynomial ℝ) (μ w x : ℝ) :
    (normalized F μ w).eval x = (F.eval 0 - F.eval (-w*x)) / (w*Real.sqrt μ) := by
  simp only [normalized,eval_mul,eval_sub,eval_comp,eval_C,eval_X]
  ring

theorem normalized_zero (F : Polynomial ℝ) (μ w : ℝ) : (normalized F μ w).eval 0 = 0 := by
  simp [normalized_eval]

theorem normalize {F : Polynomial ℝ} {μ : ℝ} {d : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ) :
    ∃ w : ℝ, 0 < w ∧ (normalized F μ w).Monic ∧ (normalized F μ w).natDegree = d := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  let w := (Real.sqrt μ / F.leadingCoeff) ^ (((d-1 : ℕ) : ℝ)⁻¹)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w^(d-1) = Real.sqrt μ / F.leadingCoeff :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hpow : w^d = (Real.sqrt μ / F.leadingCoeff)*w := by
    conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ]
    rw [hw']
  let Q := C (-w) * X
  have hQ : Q.natDegree = 1 := by
    unfold Q
    rw [natDegree_C_mul (neg_ne_zero.mpr hw.ne'),natDegree_X]
  have he : (F.comp Q).natDegree = d := by rw [natDegree_comp,hd,hQ,mul_one]
  have hl' : (C (F.eval 0)).natDegree < (F.comp Q).natDegree := by rw [natDegree_C,he]; omega
  change ∃ w, _
  refine ⟨w,hw,?_,?_⟩
  · change (C (-(w*Real.sqrt μ)⁻¹) * (F.comp Q - C (F.eval 0))).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_sub_of_degree_lt (degree_lt_degree hl'),
      leadingCoeff_comp (by omega : Q.natDegree ≠ 0),hd]
    dsimp only [Q]
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,ho.neg_pow,hpow]
    field_simp
  · unfold normalized
    rw [natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (mul_pos hw hs).ne')), natDegree_sub_eq_left_of_natDegree_lt hl',he]

def classicalField (f : Polynomial ℝ) : Hilbert16.Field :=
  ![MvPolynomial.X 1 - f.eval₂ MvPolynomial.C (MvPolynomial.X 0), -MvPolynomial.X 0]

theorem field_eval (f : Polynomial ℝ) (z : Plane) :
    velocity (classicalField f) z = rhs f z := by
  have h : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
    ext x
    simp
  funext j
  fin_cases j
  · simp [velocity,classicalField,rhs,Polynomial.hom_eval₂,h]
  · simp [velocity,classicalField,rhs]

theorem cycle_eval (f : Polynomial ℝ) (C : Set Plane) :
    LimitCycle (classicalField f) C ↔ IsolatedCycle f C := by
  simp only [LimitCycle,PeriodicOrbit,Solves,field_eval,IsolatedCycle,PeriodicTrajectory,
    Function.Periodic]

end Thirteen.Classic
