module

public import Thirteen.Nest.Drift

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Hilbert16.LocalFlow Hilbert16.Continuation

/-- Tilt the primitive of a classical Liénard field by a scalar multiple of a monomial. -/
def tiltAt (f : Polynomial ℝ) (j : ℕ) (p : ℝ) := f + Polynomial.C p * Polynomial.X ^ j

def tilting (f : Polynomial ℝ) (j : ℕ) (p : ℝ) := classicalField (tiltAt f j p)

def tiltedRet (f : Polynomial ℝ) (j : ℕ) (p y : ℝ) := returnMap (tilting f j p) 0 y

theorem tilting_eval (f : Polynomial ℝ) (j : ℕ) (p : ℝ) (z : Plane) :
    velocity (tilting f j p) z = ![z 1 - f.eval (z 0) - p * z 0 ^ j, -(z 0)] := by
  simp [tilting, field_eval, rhs, tiltAt, sub_sub]

private def tiltFamily (f : Polynomial ℝ) (j : ℕ) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v a := velocity (tilting f j a.2)
  speed a q := insertCoord 0 (onCurve (classicalField f 0) q - a.2 • onCurve (MvPolynomial.X 0 ^ j) q)
    + insertCoord 1 (onCurve (classicalField f 1) q)
  speed_apply a q t := by
    funext i
    fin_cases i <;> simp [insertCoord, velocity, onCurve, tilting, classicalField, tiltAt,
      sub_sub]
  analytic_speed z := by
    have hc (g : MvPolynomial (Fin 2) ℝ) : AnalyticAt ℝ (fun w : (State ℝ × ℝ) × Curve =>
        onCurve g w.2) z := (analytic_onCurve g _).comp analyticAt_snd
    have hp : AnalyticAt ℝ (fun w : (State ℝ × ℝ) × Curve => w.1.1.2) z :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
    exact (((insertCoord 0).analyticAt _).comp
      ((hc _).fun_sub (hp.fun_smul (hc _)))).fun_add (((insertCoord 1).analyticAt _).comp (hc _))

theorem tilt_local (f : Polynomial ℝ) (j : ℕ) (q : State ℝ) :
    ∃ F, Runs (tilting f j) F q 0 := by
  obtain ⟨F,ha,hi,he⟩ := (tiltFamily f j).construct q
  refine ⟨F,hi,?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

open Polynomial

@[simp] theorem tiltAt_zero (f : Polynomial ℝ) (j : ℕ) : tiltAt f j 0 = f := by
  simp [tiltAt]

theorem tiltAt_data {f : Polynomial ℝ} {d j : ℕ}
    (hm : f.Monic) (hd : f.natDegree = d) (h0 : f.eval 0 = 0) (hj : 0 < j) (hn : j < d) (p : ℝ) :
    (tiltAt f j p).Monic ∧ (tiltAt f j p).natDegree = d ∧ (tiltAt f j p).eval 0 = 0 := by
  have hl : (C p * X ^ j).natDegree < f.natDegree := by
    have := natDegree_mul_le (p := C p) (q := X ^ j)
    rw [natDegree_C,natDegree_X_pow] at this
    omega
  refine ⟨?_,?_,?_⟩
  · unfold tiltAt Monic
    rwa [leadingCoeff_add_of_degree_lt' (degree_lt_degree hl)]
  · unfold tiltAt
    rw [natDegree_add_eq_left_of_natDegree_lt hl,hd]
  · simp [tiltAt,h0,hj.ne']

theorem tiltAt_coeff (f : Polynomial ℝ) (j l : ℕ) (p : ℝ) :
    (tiltAt f j p).coeff l = f.coeff l + if l = j then p else 0 := by
  simp [tiltAt,Polynomial.coeff_X_pow]

end Thirteen.Classic
