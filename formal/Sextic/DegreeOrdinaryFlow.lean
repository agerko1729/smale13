module

public import Sextic.DegreeBottom

@[expose] public section

/-!
# The cleared field as an analytic two-parameter family

Curve substitution and its analyticity for a fixed polynomial are adapted
from A. Gerko, hilbert-16-uniform, Hilbert16/LocalFlow/Velocity.lean.
-/

noncomputable section
namespace Sextic.Degree
open Hilbert16 Hilbert16.LocalFlow Hilbert16.Continuation Filter Set Topology

def ordinaryField (A : Data) (q : ℝ × ℝ) := clearedField (Passage.perturbed A q.1 q.2)

def onCurve (P : MvPolynomial (Fin 2) ℝ) (q : Curve) : ScalarCurve :=
  ⟨fun s => MvPolynomial.eval (q s) P, P.continuous_eval.comp q.continuous⟩

theorem analytic_onCurve (P : MvPolynomial (Fin 2) ℝ) (q : Curve) :
    AnalyticAt ℝ (onCurve P) q := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have h : onCurve (MvPolynomial.C a) = fun _ => ContinuousMap.const I a := by
        ext r t
        exact MvPolynomial.eval_C a
      rw [h]
      exact analyticAt_const
  | add P Q hP hQ =>
      have h : onCurve (P + Q) = fun r => onCurve P r + onCurve Q r := by
        ext r t
        exact map_add (MvPolynomial.eval (r t)) _ _
      rw [h]
      exact hP.fun_add hQ
  | mul_X P i hP =>
      let L : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have h : onCurve (P * MvPolynomial.X i) =
          fun r => onCurve P r * (L.compLeftContinuous ℝ I) r := by
        ext r t
        change MvPolynomial.eval (r t) _ = MvPolynomial.eval (r t) P * r t i
        rw [map_mul, MvPolynomial.eval_X]
      rw [h]
      exact hP.fun_mul ((L.compLeftContinuous ℝ I).analyticAt q)

def insertCoord (i : Fin 2) : ScalarCurve →L[ℝ] Curve :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1 : Plane)).compLeftContinuous ℝ I

abbrev Inputs := Source (ℝ × ℝ) × Curve

private def Good (f : ℝ × ℝ → Poly) : Prop :=
  ∀ z : Inputs, AnalyticAt ℝ (fun w : Inputs => onCurve (f w.1.1.2) w.2) z

private lemma Good.const (p : Poly) : Good (fun _ => p) :=
  fun _ => (analytic_onCurve p _).comp analyticAt_snd

private lemma Good.scalar {f : ℝ × ℝ → ℝ} (h : ∀ z, AnalyticAt ℝ f z) :
    Good (fun z => MvPolynomial.C (f z)) := by
  have he (x : ℝ) (q : Curve) : onCurve (MvPolynomial.C x) q = x • (1 : ScalarCurve) := by
    ext t
    simp [onCurve]
  intro z
  simp only [he]
  have hp : AnalyticAt ℝ (fun w : Inputs => w.1.1.2) z :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  exact ((h _).comp hp).fun_smul analyticAt_const

private lemma Good.mul {f g : ℝ × ℝ → Poly} (h : Good f) (k : Good g) :
    Good (fun z => f z * g z) := by
  have he (x y : Poly) (q : Curve) : onCurve (x*y) q = onCurve x q * onCurve y q := by
    ext t
    exact map_mul (MvPolynomial.eval (q t)) _ _
  intro z
  simp only [he]
  exact (h z).fun_mul (k z)

private lemma Good.add {f g : ℝ × ℝ → Poly} (h : Good f) (k : Good g) :
    Good (fun z => f z + g z) := by
  have he (x y : Poly) (q : Curve) : onCurve (x+y) q = onCurve x q + onCurve y q := by
    ext t
    exact map_add (MvPolynomial.eval (q t)) _ _
  intro z
  simp only [he]
  exact (h z).fun_add (k z)

private lemma Good.sub {f g : ℝ × ℝ → Poly} (h : Good f) (k : Good g) :
    Good (fun z => f z - g z) := by
  have he (x y : Poly) (q : Curve) : onCurve (x-y) q = onCurve x q - onCurve y q := by
    ext t
    exact map_sub (MvPolynomial.eval (q t)) _ _
  intro z
  simp only [he]
  exact (h z).fun_sub (k z)

private lemma Good.pow {f : ℝ × ℝ → Poly} (h : Good f) (n : ℕ) :
    Good (fun z => (f z)^n) := by
  have he (x : Poly) (q : Curve) : onCurve (x^n) q = (onCurve x q)^n := by
    ext t
    exact map_pow (MvPolynomial.eval (q t)) _ _
  intro z
  simp only [he]
  exact (h z).fun_pow n

private theorem good_field (A : Data) (i : Fin 2) : Good (fun z => ordinaryField A z i) := by
  let a := fun z : ℝ × ℝ => Passage.perturbed A z.1 z.2
  have c := Good.const
  have hd (z : ℝ × ℝ) : AnalyticAt ℝ (fun z => (a z).d) z := analyticAt_fst.fun_pow _
  have hr (z : ℝ × ℝ) : AnalyticAt ℝ (fun z => (a z).ρ) z := (hd z).fun_pow _
  have hm (z : ℝ × ℝ) : AnalyticAt ℝ (fun z => (a z).μ) z := (hd z).fun_pow _
  have d₂ := Good.scalar (fun z => (hd z).fun_pow 2)
  have r₂ := Good.scalar (fun z => (hr z).fun_pow 2)
  have e : Good (fun z => MvPolynomial.C (a z).ε) := Good.scalar (fun _ => analyticAt_snd)
  have d : Good (fun z => D (a z)) := c (D A)
  have zn : Good (fun z => zNum (a z)) :=
    ((d₂.mul (c (horizontal A.W))).mul (c (horizontal A.E ^ 2))).sub
      (c (MvPolynomial.X 1 ^ 2 * horizontal A.U))
  have zd : Good (fun z => zDen (a z)) :=
    (c (horizontal A.E ^ 2)).mul ((c (MvPolynomial.X 1 ^ 2)).add d₂)
  have ln₁ : Good (fun z => MvPolynomial.C (2*(a z).ρ^2)) :=
    Good.scalar (fun z => analyticAt_const.fun_mul ((hr z).fun_pow _))
  have ln : Good (fun z => lNum (a z)) :=
    ((ln₁.mul (c (MvPolynomial.X 1))).mul (c (MvPolynomial.X 0))).mul
      (c (MvPolynomial.C 1 - MvPolynomial.X 0 ^ 2))
  have ld₁ : Good (fun z => MvPolynomial.C ((A.c-2)*(a z).ρ^2)) :=
    Good.scalar (fun z => analyticAt_const.fun_mul ((hr z).fun_pow _))
  have ld : Good (fun z => lDen (a z)) :=
    ((c (MvPolynomial.X 1 ^ 2)).add r₂).mul
      (((c (MvPolynomial.C A.c * MvPolynomial.X 1 ^ 2)).add (ld₁.mul (c (MvPolynomial.X 0 ^ 2)))).add
        (Good.scalar (fun z => (hr z).fun_pow 3)))
  have jn : Good (fun z => jNum (a z)) :=
    ((Good.scalar hm).mul (c (horizontal A.W ^ 2))).mul (c (MvPolynomial.X 0 ^ 2))
  have jd : Good (fun z => jDen (a z)) :=
    ((c (MvPolynomial.X 1 ^ 2)).add
      ((Good.scalar (fun z => (hm z).fun_pow 2)).mul (c (horizontal A.W ^ 2)))).add
        (Good.scalar (fun z => (hm z).fun_pow 4))
  have bn₁ : Good (fun z => MvPolynomial.C ((a z).d / (2*A.K))) := by
    simp only [div_eq_mul_inv]
    exact Good.scalar (fun z => (hd z).fun_mul analyticAt_const)
  have bn : Good (fun z => bNum (a z)) := bn₁.mul (c (horizontal A.S))
  have bd : Good (fun z => bDen (a z)) :=
    (c ((MvPolynomial.X 1 + MvPolynomial.C (2*A.R))^2)).add d₂
  fin_cases i
  · exact (((d.mul (((zd.mul ld).mul jd).mul bd)).add (((zn.mul ln).mul jd).mul bd)).add
        ((((e.mul jn).mul zd).mul ld).mul bd)).sub ((((e.mul bn).mul zd).mul ld).mul jd)
  · exact ((zn.mul ld).mul jd).mul bd

private def ordinaryFamily (A : Data) : Family (State (ℝ × ℝ)) where
  start := ContinuousLinearMap.fst ℝ Plane (ℝ × ℝ)
  v w := velocity (ordinaryField A w.2)
  speed w q :=
    insertCoord 0 (onCurve (ordinaryField A w.2 0) q) +
    insertCoord 1 (onCurve (ordinaryField A w.2 1) q)
  speed_apply w q t := by
    funext i
    fin_cases i <;> simp [insertCoord, velocity, onCurve]
  analytic_speed z := by
    exact (((insertCoord 0).analyticAt _).comp (good_field A 0 z)).fun_add
      (((insertCoord 1).analyticAt _).comp (good_field A 1 z))

theorem ordinary_local (A : Data) (q : State (ℝ × ℝ)) :
    ∃ F, Runs (ordinaryField A) F q 0 := by
  obtain ⟨F, ha, hi, he⟩ := (ordinaryFamily A).construct q
  refine ⟨F, hi, ?_⟩
  rintro t ⟨ht,ht'⟩
  have : t = 0 := le_antisymm ht' ht
  subst t
  exact ⟨ha,he⟩

/-- The scalar multiplying the reference at zero width. It vanishes
precisely on the two singular lines. -/
def zeroSpeed (A : Data) (x : Plane) : ℝ :=
  A.E.eval (x 0)^2 * x 1 ^ 8 * A.c * (x 1 + 2*A.R)^2

def Ordinary (A : Data) (x : Plane) : Prop := x 1 ≠ 0 ∧ x 1 ≠ -2*A.R

theorem zeroSpeed_positive {A : Data} (ha : A.regular) {x : Plane} (hx : Ordinary A x) :
    0 < zeroSpeed A x := by
  have he := ha.2.2.2 (x 0)
  have hc : 0 < A.c := by linarith [two_lt_c ha]
  have hz := hx.1
  have hz' : x 1 + 2*A.R ≠ 0 := by intro h; apply hx.2; linarith
  unfold zeroSpeed
  positivity

theorem zeroSpeed_continuous (A : Data) : Continuous (zeroSpeed A) := by
  unfold zeroSpeed
  fun_prop

theorem zeroVelocity {A : Data} (ha : A.regular) (ε : ℝ) (x : Plane) :
    velocity (ordinaryField A (0,ε)) x = zeroSpeed A x • reference A x := by
  have he := ha.2.2.2 (x 0)
  have hr := ha.2.2.1.ne'
  have hk := (sub_pos.mpr ha.2.1).ne'
  funext i
  fin_cases i <;> simp [ordinaryField, clearedField, cleared, velocity,
    denominator, zDen, zNum, lDen, lNum, jDen, jNum, bDen, bNum, D,
    Passage.perturbed, Passage.atWidth, Data.ρ, Data.μ, Data.c,
    zeroSpeed, reference, gPrime] <;> field_simp

theorem ReferenceLeg.runs {A : Data} (ha : A.regular) {cut : ℝ} {x y : Plane}
    (h : ReferenceLeg A cut x y) :
    ∃ T > 0, ∃ F, Runs (ordinaryField A) F (x,(0,0)) T ∧ F ((x,(0,0)),T) = y ∧
      Ordinary A x ∧ Ordinary A y ∧ ∀ t ∈ Ioo 0 T, Away cut (F ((x,(0,0)),t)) := by
  obtain ⟨S,hS,z,hx,hy,hd,ho,haway⟩ := h
  have hc : ContinuousOn z (Icc 0 S) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc 0 S) : 0 < zeroSpeed A (z t) :=
    zeroSpeed_positive ha (ho t ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivAt z ((zeroSpeed A (z t))⁻¹ • velocity (ordinaryField A (0,0)) (z t)) t := by
    rw [zeroVelocity ha, smul_smul, inv_mul_cancel₀ (hp t ht).ne', one_smul]
    exact hd t ht
  obtain ⟨T,hT,e,e₀,e₁,hz⟩ := reparam_arc (v := velocity (ordinaryField A (0,0))) hS
    (((zeroSpeed_continuous A).comp_continuousOn hc).inv₀ (fun t ht => (hp t ht).ne'))
    (fun t ht => inv_pos.mpr (hp t ht)) hv
  obtain ⟨F,hF,hf⟩ := runs_along (κ := (0,0)) (γ := z ∘ e) hT.le (ordinary_local A) hz
  have hx' : (z ∘ e) 0 = x := by rw [Function.comp_apply,e₀,hx]
  rw [hx'] at hF hf
  refine ⟨T,hT,F,hF,?_, hx ▸ ho 0 ⟨le_rfl,hS.le⟩,hy ▸ ho S ⟨hS.le,le_rfl⟩,?_⟩
  · exact (hf ⟨hT.le,le_rfl⟩).trans (by rw [Function.comp_apply,e₁,hy])
  · intro t ht
    rw [show F ((x,(0,0)),t) = z (e t) from hf ⟨ht.1.le,ht.2.le⟩]
    exact haway _ ⟨e₀ ▸ e.strictMono ht.1, e₁ ▸ e.strictMono ht.2⟩

end Sextic.Degree
