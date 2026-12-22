module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Degree of the polynomial field

We use the numerators and denominators in (6) of `paper/sextic.tex`.
The support weight of a monomial `t^i z^j` is `i + m*j`.
After (11) the field has total degree at most `29*b-1` for `m=b^2`.
-/

noncomputable section

namespace Sextic.Degree

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Exponent := Fin 2 →₀ ℕ

def wt (m : ℕ) (i : Exponent) : ℕ := i 0 + m * i 1
def wd (m : ℕ) (p : Poly) : ℕ := p.support.sup (wt m)

private lemma wt_add (m : ℕ) (i j : Exponent) :
    wt m (i + j) ≤ wt m i + wt m j := by
  simp only [wt, Finsupp.add_apply, mul_add]
  omega

private lemma wc (m : ℕ) (r : ℝ) : wd m (C r) ≤ 0 := by
  apply Finset.sup_le
  intro i hi
  have : i = 0 := Finset.mem_singleton.mp (support_monomial_subset hi)
  simp [this, wt]

private lemma wx (m : ℕ) : wd m (X 0) ≤ 1 := by
  simp [wd, support_X, wt]

private lemma wz (m : ℕ) : wd m (X 1) ≤ m := by
  simp [wd, support_X, wt]

private lemma wmul {m u v : ℕ} {p q : Poly} (h : wd m p ≤ u) (k : wd m q ≤ v) :
    wd m (p * q) ≤ u + v :=
  (AddMonoidAlgebra.sup_support_coeff_mul_le (fun {_ _} => wt_add m _ _) p q).trans
    (add_le_add h k)

private lemma wadd {m u v : ℕ} {p q : Poly} (h : wd m p ≤ u) (k : wd m q ≤ v) :
    wd m (p + q) ≤ max u v :=
  (AddMonoidAlgebra.sup_support_coeff_add_le (wt m) p q).trans (max_le_max h k)

private lemma wsub {m u v : ℕ} {p q : Poly} (h : wd m p ≤ u) (k : wd m q ≤ v) :
    wd m (p - q) ≤ max u v := by
  rw [sub_eq_add_neg]
  apply wadd h
  simpa only [wd, support_neg] using k

private lemma wpow {m u : ℕ} {p : Poly} (n : ℕ) (h : wd m p ≤ u) :
    wd m (p ^ n) ≤ n * u := by
  apply le_trans _ (Nat.mul_le_mul_left n h)
  exact AddMonoidAlgebra.sup_support_pow_le (degb := wt m) (by simp [wt]) (wt_add m) n p

/-- Embed a univariate polynomial in the horizontal coordinate. -/
def horizontal (p : Polynomial ℝ) : Poly :=
  ∑ i ∈ p.support, C (p.coeff i) * X 0 ^ i

@[simp] theorem eval_horizontal (p : Polynomial ℝ) (v : Fin 2 → ℝ) :
    eval v (horizontal p) = p.eval (v 0) := by
  simp [horizontal, Polynomial.eval_eq_sum, Polynomial.sum]

theorem wd_horizontal (m : ℕ) (p : Polynomial ℝ) :
    wd m (horizontal p) ≤ p.natDegree := by
  apply Finset.sup_le
  intro i hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp (support_sum hi)
  have h := wmul (wc m (p.coeff j)) (wpow j (wx m))
  simp only [zero_add, mul_one] at h
  exact (Finset.le_sup (f := wt m) hij).trans (h.trans (Polynomial.le_natDegree_of_mem_supp j hj))

/-- `g' = U/E²` on the real line in the intended application. -/
structure Data where
  E : Polynomial ℝ
  U : Polynomial ℝ
  W : Polynomial ℝ
  S : Polynomial ℝ
  R : ℝ
  d : ℝ
  K : ℝ
  ε : ℝ

def Data.bounded (a : Data) (m : ℕ) : Prop :=
  a.E.natDegree ≤ 2*m ∧ a.U.natDegree ≤ 5*m ∧
  a.W.natDegree ≤ 6*m ∧ a.S.natDegree ≤ 2*m+3

def Data.ρ (a : Data) : ℝ := a.d^2
def Data.μ (a : Data) : ℝ := a.d^4
def Data.c (a : Data) : ℝ := 2*a.K / (a.K-1)

/-! The scalar 1/(2K) belongs to the numerator of B. -/

def D (a : Data) : Poly := C 1 + X 1 * C (1 / (2*a.R))

def zNum (a : Data) : Poly :=
  C (a.d^2) * horizontal a.W * horizontal a.E ^ 2 - X 1 ^ 2 * horizontal a.U

def zDen (a : Data) : Poly := horizontal a.E ^ 2 * (X 1 ^ 2 + C (a.d^2))

def lNum (a : Data) : Poly :=
  C (2*a.ρ^2) * X 1 * X 0 * (C 1 - X 0 ^ 2)

def lDen (a : Data) : Poly :=
  (X 1 ^ 2 + C (a.ρ^2)) *
    (C a.c * X 1 ^ 2 + C ((a.c-2)*a.ρ^2) * X 0 ^ 2 + C (a.ρ^3))

def jNum (a : Data) : Poly := C a.μ * horizontal a.W ^ 2 * X 0 ^ 2

def jDen (a : Data) : Poly := X 1 ^ 2 + C (a.μ^2) * horizontal a.W ^ 2 + C (a.μ^4)

def bNum (a : Data) : Poly := C (a.d / (2*a.K)) * horizontal a.S

def bDen (a : Data) : Poly := (X 1 + C (2*a.R)) ^ 2 + C (a.d^2)

def denominator (a : Data) : Poly := zDen a * lDen a * jDen a * bDen a

/-- The two components after multiplying equation (6) by its common denominator. -/
def cleared (a : Data) : Poly × Poly :=
  (D a * denominator a + zNum a * lNum a * jDen a * bDen a
    + C a.ε * jNum a * zDen a * lDen a * bDen a
    - C a.ε * bNum a * zDen a * lDen a * jDen a,
   zNum a * lDen a * jDen a * bDen a)

/-- Each term is estimated separately before adding. This retains the correlation
between horizontal and vertical exponents that a bidegree rectangle loses. -/
theorem cleared_degree {m : ℕ} (hm : 1 ≤ m) (a : Data) (ha : a.bounded m) :
    wd m (cleared a).1 ≤ 25*m+3 ∧ wd m (cleared a).2 ≤ 28*m := by
  rcases ha with ⟨hE, hU, hW, hS⟩
  have e := (wd_horizontal m a.E).trans hE
  have u := (wd_horizontal m a.U).trans hU
  have w := (wd_horizontal m a.W).trans hW
  have s := (wd_horizontal m a.S).trans hS
  have d : wd m (D a) ≤ m :=
    (wadd (wc m 1) (wmul (wz m) (wc m (1/(2*a.R))))).trans (by omega)
  have zn : wd m (zNum a) ≤ 10*m :=
    (wsub (wmul (wmul (wc m (a.d^2)) w) (wpow 2 e)) (wmul (wpow 2 (wz m)) u)).trans
      (by omega)
  have zd : wd m (zDen a) ≤ 6*m :=
    (wmul (wpow 2 e) (wadd (wpow 2 (wz m)) (wc m (a.d^2)))).trans (by omega)
  have ln : wd m (lNum a) ≤ m+3 :=
    (wmul (wmul (wmul (wc m (2*a.ρ^2)) (wz m)) (wx m))
      (wsub (wc m 1) (wpow 2 (wx m)))).trans (by omega)
  have ld : wd m (lDen a) ≤ 4*m :=
    (wmul (wadd (wpow 2 (wz m)) (wc m (a.ρ^2)))
      (wadd (wadd (wmul (wc m a.c) (wpow 2 (wz m)))
        (wmul (wc m ((a.c-2)*a.ρ^2)) (wpow 2 (wx m)))) (wc m (a.ρ^3)))).trans (by omega)
  have jn : wd m (jNum a) ≤ 12*m+2 :=
    (wmul (wmul (wc m a.μ) (wpow 2 w)) (wpow 2 (wx m))).trans (by omega)
  have jd : wd m (jDen a) ≤ 12*m :=
    (wadd (wadd (wpow 2 (wz m)) (wmul (wc m (a.μ^2)) (wpow 2 w)))
      (wc m (a.μ^4))).trans (by omega)
  have bn : wd m (bNum a) ≤ 2*m+3 :=
    (wmul (wc m (a.d/(2*a.K))) s).trans (by omega)
  have bd : wd m (bDen a) ≤ 2*m :=
    (wadd (wpow 2 (wadd (wz m) (wc m (2*a.R)))) (wc m (a.d^2))).trans (by omega)
  have t₁ := wmul d (wmul (wmul (wmul zd ld) jd) bd)
  have t₂ := wmul (wmul (wmul zn ln) jd) bd
  have t₃ := wmul (wmul (wmul (wmul (wc m a.ε) jn) zd) ld) bd
  have t₄ := wmul (wmul (wmul (wmul (wc m a.ε) bn) zd) ld) jd
  constructor
  · exact (wsub (wadd (wadd t₁ t₂) t₃) t₄).trans (by omega)
  · exact (wmul (wmul (wmul zn ld) jd) bd).trans (by omega)

/-- Inverse vertical coordinate of the polynomial shear. -/
def vertical (b : ℕ) (κ : ℝ) : Poly := (X 1 - X 0 ^ b) * C κ⁻¹

/-- Replace each `t^(b*q+r) z^j` by `x^r y^q ((y-x^b)/κ)^j`. -/
def compress (b : ℕ) (κ : ℝ) (p : Poly) : Poly :=
  ∑ i ∈ p.support,
    C (p.coeff i) * X 0 ^ (i 0 % b) * X 1 ^ (i 0 / b) * vertical b κ ^ (i 1)

/-- Equation (11) multiplies by the Jacobian *after* the monomial replacement. -/
def physical (a : Data) (b : ℕ) (κ : ℝ) : Poly × Poly :=
  let f := compress b κ (cleared a).1
  let g := compress b κ (cleared a).2
  (f, C (b : ℝ) * X 0 ^ (b-1) * f + C κ * g)

private lemma tmul {u v : ℕ} {p q : Poly} (h : p.totalDegree ≤ u) (k : q.totalDegree ≤ v) :
    (p*q).totalDegree ≤ u+v :=
  (totalDegree_mul p q).trans (add_le_add h k)

private lemma tc (r : ℝ) : (C r : Poly).totalDegree ≤ 0 := (totalDegree_C _).le
private lemma tx (j : Fin 2) (i : ℕ) : (X j ^ i : Poly).totalDegree ≤ i :=
  (totalDegree_X_pow ..).le

theorem vertical_degree {b : ℕ} (hb : 1 ≤ b) (κ : ℝ) :
    (vertical b κ).totalDegree ≤ b := by
  have h : (X 1 - X 0 ^ b : Poly).totalDegree ≤ b :=
    (totalDegree_sub _ _).trans (max_le (by simpa using hb) (tx 0 b))
  exact (tmul h (tc κ⁻¹)).trans (by omega)

/-- Dividing the weight by b bounds the contribution of the quotient and
of the vertical variable. Only the horizontal remainder costs up to b−1. -/
theorem compress_degree {b n : ℕ} (hb : 1 ≤ b) (κ : ℝ) (p : Poly)
    (h : wd (b^2) p ≤ n*b^2) :
    (compress b κ p).totalDegree ≤ (b-1) + n*b := by
  apply totalDegree_finsetSum_le
  intro i hi
  have hw : i 0 + b^2 * i 1 ≤ n*b^2 :=
    (Finset.le_sup (f := wt (b^2)) hi).trans h
  have hr : i 0 % b < b := Nat.mod_lt _ hb
  have hq : i 0 / b + i 1 * b ≤ n*b := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b * (i 0 / b + i 1 * b) = i 0 / b * b + b^2 * i 1 := by ring
      _ ≤ i 0 + b^2 * i 1 := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ n*b^2 := hw
      _ = b * (n*b) := by ring
  have hv : (vertical b κ ^ (i 1)).totalDegree ≤ i 1 * b :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (vertical_degree hb κ))
  exact (tmul (tmul (tmul (tc (p.coeff i)) (tx 0 (i 0 % b))) (tx 1 (i 0 / b))) hv).trans
    (by omega)

/-- Degree bound for the actual polynomial pair, without any dynamical assumptions. -/
theorem physical_degree {b : ℕ} (hb : 2 ≤ b) (a : Data) (ha : a.bounded (b^2)) (κ : ℝ) :
    max (physical a b κ).1.totalDegree (physical a b κ).2.totalDegree ≤ 29*b-1 := by
  have hm : 4 ≤ b^2 := by nlinarith
  obtain ⟨h₁, h₂⟩ := cleared_degree (by omega) a ha
  have h₁' : wd (b^2) (cleared a).1 ≤ 26*b^2 := by omega
  have hf := compress_degree (by omega) κ _ h₁'
  have hg := compress_degree (by omega) κ _ h₂
  apply max_le
  · exact hf.trans (by omega)
  · apply (totalDegree_add _ _).trans
    exact max_le ((tmul (tmul (tc (b : ℝ)) (tx 0 (b-1))) hf).trans (by omega))
      ((tmul (tc κ) hg).trans (by omega))

end Sextic.Degree
