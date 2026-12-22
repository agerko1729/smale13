module

public import Thirteen.Classic.Normalization
public import Sextic.DegreeOrdinaryFlow
public import Sextic.DegreeHit

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Hilbert16.LocalFlow Hilbert16.Continuation

/-- Tilt the primitive of a classical Liénard field by a linear term. -/
def shifted (f : Polynomial ℝ) (p : ℝ) := f + Polynomial.C p * Polynomial.X

def drifting (f : Polynomial ℝ) (p : ℝ) := classicalField (shifted f p)

def ret (f : Polynomial ℝ) (p y : ℝ) := returnMap (drifting f p) 0 y

theorem drifting_eval (f : Polynomial ℝ) (p : ℝ) (z : Plane) :
    velocity (drifting f p) z = ![z 1 - f.eval (z 0) - p * z 0, -(z 0)] := by
  simp [drifting, field_eval, rhs, shifted, sub_sub]

private def driftFamily (f : Polynomial ℝ) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v a := velocity (drifting f a.2)
  speed a q := insertCoord 0 (onCurve (classicalField f 0) q - a.2 • onCurve (MvPolynomial.X 0) q)
    + insertCoord 1 (onCurve (classicalField f 1) q)
  speed_apply a q t := by
    funext i
    fin_cases i <;> simp [insertCoord, velocity, onCurve, drifting, classicalField, shifted,
      sub_sub]
  analytic_speed z := by
    have hc (g : MvPolynomial (Fin 2) ℝ) : AnalyticAt ℝ (fun w : (State ℝ × ℝ) × Curve =>
        onCurve g w.2) z := (analytic_onCurve g _).comp analyticAt_snd
    have hp : AnalyticAt ℝ (fun w : (State ℝ × ℝ) × Curve => w.1.1.2) z :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
    exact (((insertCoord 0).analyticAt _).comp
      ((hc _).fun_sub (hp.fun_smul (hc _)))).fun_add (((insertCoord 1).analyticAt _).comp (hc _))

theorem drift_local (f : Polynomial ℝ) (q : State ℝ) :
    ∃ F, Runs (drifting f) F q 0 := by
  obtain ⟨F,ha,hi,he⟩ := (driftFamily f).construct q
  refine ⟨F,hi,?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

end Thirteen.Classic
