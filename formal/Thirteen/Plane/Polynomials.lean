module

public import Thirteen.Forcing
public import Sextic.Orbit.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Thirteen
open Hilbert16 MvPolynomial
namespace Forcing

abbrev PP := MvPolynomial (Fin 2) ℝ

/-- The label is the shift minus the squared radius. -/
def Q : PP := X 0 ^ 2 + X 1 ^ 2
def S (b : ℝ) : PP := C b - Q
def aff (b α β : ℝ) : PP := C α * S b + C β

variable {L : ℕ} (F : Forcing L)

def denP (b : ℝ) (j : Fin L) : PP :=
  (C F.lam * Q + (X 0 * C (Real.cos (F.phase j)) + X 1 * C (Real.sin (F.phase j)))^2) *
  ((aff b (F.g j).c (F.g j).d)^2 + C F.eps * (C 1 + (S b)^2))

def numP (b : ℝ) (j : Fin L) : PP :=
  C (F.coeff j) * Q * aff b (F.g j).a (F.g j).b * aff b (F.g j).c (F.g j).d

def denom (b : ℝ) : PP := ∏ j, F.denP b j
def numer (b : ℝ) : PP :=
  ∑ j, F.numP b j * ∏ k ∈ Finset.univ.erase j, F.denP b k

def clockP (b : ℝ) : PP := C 2 * Q * F.denom b
def spin (b : ℝ) : PP := C F.omega * F.clockP b

def field (b : ℝ) : Hilbert16.Field :=
  ![-(F.spin b * X 1) - F.numer b * X 0, F.spin b * X 0 - F.numer b * X 1]

private lemma dx (i : Fin 2) : (X i : PP).totalDegree ≤ 1 := by simp
private lemma dc (a : ℝ) : (C a : PP).totalDegree ≤ 0 := by simp
private lemma dm {p q : PP} {u v : ℕ} (h : p.totalDegree ≤ u) (k : q.totalDegree ≤ v) :
    (p*q).totalDegree ≤ u+v := (totalDegree_mul ..).trans (add_le_add h k)
private lemma da {p q : PP} {u v : ℕ} (h : p.totalDegree ≤ u) (k : q.totalDegree ≤ v) :
    (p+q).totalDegree ≤ max u v := (totalDegree_add ..).trans (max_le_max h k)
private lemma ds {p q : PP} {u v : ℕ} (h : p.totalDegree ≤ u) (k : q.totalDegree ≤ v) :
    (p-q).totalDegree ≤ max u v := (totalDegree_sub ..).trans (max_le_max h k)
private lemma dn {p : PP} {u : ℕ} (h : p.totalDegree ≤ u) :
    (-p).totalDegree ≤ u := by simpa using h
private lemma d2 {p : PP} {u : ℕ} (h : p.totalDegree ≤ u) :
    (p^2).totalDegree ≤ 2*u := (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 h)

private lemma dQ : Q.totalDegree ≤ 2 := da (d2 (dx 0)) (d2 (dx 1))
private lemma dS (b : ℝ) : (S b).totalDegree ≤ 2 := ds (dc b) dQ
private lemma dAff (b α β : ℝ) : (aff b α β).totalDegree ≤ 2 :=
  da (dm (dc α) (dS b)) (dc β)

theorem degree_denP (b : ℝ) (j : Fin L) : (F.denP b j).totalDegree ≤ 6 :=
  dm (da (dm (dc _) dQ) (d2 (da (dm (dx _) (dc _)) (dm (dx _) (dc _)))))
    (da (d2 (dAff ..)) (dm (dc _) (da (dc _) (d2 (dS b)))))

theorem degree_numP (b : ℝ) (j : Fin L) : (F.numP b j).totalDegree ≤ 6 :=
  dm (dm (dm (dc _) dQ) (dAff ..)) (dAff ..)

theorem degree_part (b : ℝ) (A : Finset (Fin L)) :
    (∏ j ∈ A, F.denP b j).totalDegree ≤ 6*A.card := by
  calc
    _ ≤ ∑ j ∈ A, (F.denP b j).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _j ∈ A, 6 := Finset.sum_le_sum (fun j _ => F.degree_denP b j)
    _ = _ := by simp [mul_comm]

theorem degree_denom (b : ℝ) : (F.denom b).totalDegree ≤ 6*L := by
  simpa [denom] using F.degree_part b Finset.univ

theorem degree_numer (b : ℝ) : (F.numer b).totalDegree ≤ 6*L := by
  apply totalDegree_finsetSum_le
  intro j hj
  have hd := dm (F.degree_numP b j) (F.degree_part b (Finset.univ.erase j))
  have he := Finset.card_erase_add_one hj
  simp only [Finset.card_univ, Fintype.card_fin] at he
  exact hd.trans (by omega)

theorem degree_field (b : ℝ) (i : Fin 2) : (F.field b i).totalDegree ≤ 6*L+3 := by
  have h : (F.spin b).totalDegree ≤ 6*L+2 :=
    (dm (dc F.omega) (dm (dm (dc 2) dQ) (F.degree_denom b))).trans (by omega)
  have k := F.degree_numer b
  fin_cases i
  · exact (ds (dn (dm h (dx 1))) (dm k (dx 0))).trans (by omega)
  · exact (ds (dm h (dx 0)) (dm k (dx 1))).trans (by omega)

/-- Polar coordinates measured counterclockwise from the lower vertical ray. -/
def polar (r θ : ℝ) : Plane := ![r * Real.sin θ, -(r * Real.cos θ)]

@[simp] theorem polar_Q (r θ : ℝ) : eval (polar r θ) Q = r^2 := by
  simp [Q, polar, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq]

@[simp] theorem polar_S (r θ b : ℝ) : eval (polar r θ) (S b) = b-r^2 := by simp [S]
@[simp] theorem polar_aff (r θ b α β : ℝ) :
    eval (polar r θ) (aff b α β) = α*(b-r^2)+β := by simp [aff]

theorem polar_denP (b r θ : ℝ) (j : Fin L) :
    eval (polar r θ) (F.denP b j) =
    r^2 * (F.lam + Real.sin (θ-F.phase j)^2) *
      ((F.g j).den (b-r^2)^2 + F.eps*(1+(b-r^2)^2)) := by
  simp only [denP, map_add, map_mul, map_pow, eval_C, eval_X, polar_Q, polar_aff, polar_S]
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, Stage.den, Real.sin_sub]
  ring

theorem polar_numP (b r θ : ℝ) (j : Fin L) :
    eval (polar r θ) (F.numP b j) =
    F.coeff j * r^2 * (F.g j).num (b-r^2) * (F.g j).den (b-r^2) := by
  simp [numP, Stage.num, Stage.den]

theorem polar_denom_pos (b r θ : ℝ) (hr : 0 < r) : 0 < eval (polar r θ) (F.denom b) := by
  rw [denom, map_prod]
  apply Finset.prod_pos
  intro j _
  rw [polar_denP]
  have := F.lam_pos
  have := F.eps_pos
  positivity

theorem polar_clock_pos (b r θ : ℝ) (hr : 0 < r) :
    0 < eval (polar r θ) (F.clockP b) := by
  have := F.polar_denom_pos b r θ hr
  simp only [clockP, map_mul, eval_C, polar_Q]
  positivity

theorem polar_numer (b r t : ℝ) :
    eval (polar r (F.omega*t)) (F.numer b) =
      F.speed t (b-r^2) * eval (polar r (F.omega*t)) (F.denom b) := by
  let z := polar r (F.omega*t)
  have hf (j : Fin L) : eval z (F.numP b j) =
      F.pulse j t * F.regular j (b-r^2) * eval z (F.denP b j) := by
    dsimp only [z]
    rw [polar_numP, polar_denP, pulse, regular]
    have := F.lam_pos
    have := F.eps_pos
    have h : 0 < F.lam + Real.sin (F.omega*t - F.phase j)^2 := by positivity
    have h' : 0 < (F.g j).den (b-r^2)^2 + F.eps*(1+(b-r^2)^2) := by positivity
    field_simp
  change eval z (F.numer b) = F.speed t (b-r^2) * eval z (F.denom b)
  simp only [numer, denom, speed, map_sum, map_mul, map_prod, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf, mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun k => eval z (F.denP b k)) hj]

end Forcing
end Thirteen
