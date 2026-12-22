module

public import Sextic.DegreeShear
public import Sextic.DegreeFlowFamily
public import Sextic.DegreeContinuation

@[expose] public section

/-!
# Analytic dependence of the flow on the shear parameter

Substitution of (11)'s pullback into continuous curves is a finite polynomial
expression in the Banach algebra of scalar curves. The construction follows
the rotation argument of A. Gerko, Hilbert16/LocalFlow/Velocity.lean.
-/

noncomputable section

namespace Sextic.Degree

open Hilbert16 Hilbert16.LocalFlow Hilbert16.Continuation Filter Set Topology

abbrev ScalarCurve := C(I, ℝ)

def coord (i : Fin 2) : Curve →L[ℝ] ScalarCurve :=
  (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).compLeftContinuous ℝ I

def toVector (i : Fin 2) : ScalarCurve →L[ℝ] Curve :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1 : Plane)).compLeftContinuous ℝ I

def scalarSpeed (b : ℕ) (p : Poly) (κ : ℝ) (q : Curve) : ScalarCurve :=
  ∑ i ∈ p.support, ContinuousMap.const I (p.coeff i) * coord 0 q ^ (i 0 % b)
    * (coord 0 q ^ b + κ • coord 1 q) ^ (i 0 / b) * coord 1 q ^ (i 1)

private theorem scalarSpeed_apply (b : ℕ) (p : Poly) (κ : ℝ) (q : Curve) (s : I) :
    scalarSpeed b p κ q s = MvPolynomial.eval (q s) (approx b κ p) := by
  rw [eval_approx]
  change ContinuousMap.evalCLM ℝ s (scalarSpeed b p κ q) = _
  rw [scalarSpeed, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [coord]

private theorem scalarSpeed_analytic (b : ℕ) (p : Poly) (z : Source ℝ × Curve) :
    AnalyticAt ℝ (fun w : Source ℝ × Curve => scalarSpeed b p w.1.1.2 w.2) z := by
  have hκ : AnalyticAt ℝ (fun w : Source ℝ × Curve => w.1.1.2) z :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hc (i : Fin 2) : AnalyticAt ℝ (fun w : Source ℝ × Curve => coord i w.2) z :=
    ((coord i).analyticAt _).comp analyticAt_snd
  unfold scalarSpeed
  apply Finset.analyticAt_fun_sum
  intro i hi
  exact ((analyticAt_const.fun_mul ((hc 0).fun_pow _)).fun_mul
    ((((hc 0).fun_pow b).fun_add (hκ.fun_smul (hc 1))).fun_pow _)).fun_mul ((hc 1).fun_pow _)

/-- Polynomial substitution into solution curves for the lifted field. -/
def family (a : Data) (b : ℕ) : Family (State ℝ) where
  start := ContinuousLinearMap.fst ℝ Plane ℝ
  v w := velocity (approxField a b w.2)
  speed w q :=
    toVector 0 (scalarSpeed b (clearedField a 0) w.2 q) +
    toVector 1 (scalarSpeed b (clearedField a 1) w.2 q)
  speed_apply w q t := by
    funext i
    fin_cases i <;> simp [toVector, velocity, approxField, scalarSpeed_apply]
  analytic_speed z := by
    exact (((toVector 0).analyticAt _).comp (scalarSpeed_analytic b _ z)).fun_add
      (((toVector 1).analyticAt _).comp (scalarSpeed_analytic b _ z))

theorem approx_local (a : Data) (b : ℕ) (q : State ℝ) :
    ∃ F, Runs (approxField a b) F q 0 := by
  obtain ⟨F, ha, hi, he⟩ := (family a b).construct q
  refine ⟨F, hi, ?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

/-- Uniqueness on a finite closed interval. Adapted from `Sextic.Hit.stays`. -/
theorem agree_arc {V : Field} {z f : ℝ → Plane} {T : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (velocity V (z t)) t)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (velocity V (f t)) t) (hs : z 0 = f 0) :
    EqOn z f (Icc 0 T) := by
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hS := (isCompact_Icc.image_of_continuousOn hc).union (isCompact_Icc.image_of_continuousOn hd)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hS.isBounded
  let B := Metric.closedBall (0:Plane) R
  have hn := ((contDiff_velocity V).continuous_fderiv one_ne_zero).nnnorm
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Plane) R).bddAbove_image hn.continuousOn
  have hl : LipschitzOnWith K (velocity V) B :=
    (convex_closedBall (0:Plane) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (contDiff_velocity V).differentiable (by norm_num) x)
      (fun x hx => hK ⟨x,hx,rfl⟩)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => velocity V) (s := fun _ => B)
    (fun _ _ => hl) hc (fun x hx => (hz x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => hR (Or.inl ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩)) hd
    (fun x hx => (hf x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => hR (Or.inr ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩)) hs

/-- Continue jointly in time, initial state and parameter along any given
finite arc. No hypothesis of global existence for the reference is needed. -/
theorem runs_along {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : P → Field} {κ : P} {T : ℝ} {γ : ℝ → Plane} (hT : 0 ≤ T)
    (hl : ∀ q, ∃ F, Runs V F q 0)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt γ (velocity (V κ) (γ t)) t) :
    ∃ F, Runs V F (γ 0, κ) T ∧ EqOn (fun t => F ((γ 0, κ),t)) γ (Icc 0 T) := by
  have hc : ContinuousOn (fun t => (γ t, κ)) (Icc 0 T) := fun t ht =>
    ((hz t ht).continuousAt.prodMk continuousAt_const).continuousWithinAt
  obtain ⟨δ,hδ,hstep⟩ := uniform_step (isCompact_Icc.image_of_continuousOn hc) (fun q _ => hl q)
  have heq {t : ℝ} (ht : t ≤ T) {F : Evolution P} (hf : Runs V F (γ 0,κ) t) :
      EqOn (fun s => F ((γ 0,κ),s)) γ (Icc 0 t) :=
    agree_arc (V := V κ) (fun s hs => (hf.2 s hs).2.self_of_nhds)
      (fun s hs => hz s ⟨hs.1,hs.2.trans ht⟩) hf.1.self_of_nhds
  have reach (n : ℕ) : ∃ F, Runs V F (γ 0,κ) (min ((n:ℝ)*δ) T) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, min_eq_left hT] using hl (γ 0,κ)
    | succ n ih =>
      obtain ⟨F,hF⟩ := ih
      let t := min ((n:ℝ)*δ) T
      have ht : t ∈ Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
      have he : next F t (γ 0,κ) = (γ t,κ) := by
        unfold next
        rw [show F ((γ 0,κ),t) = γ t from heq ht.2 hF ⟨ht.1,le_rfl⟩]
      obtain ⟨G,hG⟩ := hstep (γ t,κ) ⟨t,ht,rfl⟩
      rw [← he] at hG
      obtain ⟨H,hH⟩ := hF.follow hG ht.1 hδ.le
      refine ⟨H,hH.restrict ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total ((n:ℝ)*δ) T with ht'|ht'
      · rw [min_eq_left ht']
        exact min_le_left _ _
      · rw [min_eq_right ht']
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  obtain ⟨F,hF⟩ := reach n
  rw [min_eq_right ((div_lt_iff₀ hδ).mp hn).le] at hF
  exact ⟨F,hF,heq le_rfl hF⟩

end Sextic.Degree
