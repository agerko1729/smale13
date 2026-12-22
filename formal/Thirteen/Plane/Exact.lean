module

public import Thirteen.Plane.Polynomials
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace Thirteen
namespace Forcing
open MvPolynomial
variable {L : ℕ} (F : Forcing L)

private lemma Q_hom : Q.IsHomogeneous 2 :=
  (isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)

private lemma Q_ne : Q ≠ 0 := by
  intro he
  have hx := polar_Q 1 0
  rw [he,map_zero] at hx
  norm_num at hx

private def ang (a c s : ℝ) : PP := C a * Q + (X 0 * C c + X 1 * C s)^2
private def reg (b c d e : ℝ) : PP := (aff b c d)^2 + C e * (C 1 + (S b)^2)

private lemma ang_hom (a c s : ℝ) : (ang a c s).IsHomogeneous 2 := by
  have h (i : Fin 2) (v : ℝ) : (X i * C v : PP).IsHomogeneous 1 :=
    (isHomogeneous_X ..).mul (isHomogeneous_C ..)
  exact ((isHomogeneous_C ..).mul Q_hom).add (((h 0 c).add (h 1 s)).pow 2)

private lemma ang_ne {a : ℝ} (ha : 0 < a) (c s : ℝ) : ang a c s ≠ 0 := by
  have h : 0 < eval (polar 1 0) (ang a c s) := by
    simp only [ang, map_add, map_mul, map_pow, eval_C, polar_Q]
    positivity
  intro he
  simp [he] at h

private lemma reg_degree (b c d : ℝ) {e : ℝ} (he : 0 < e) :
    (reg b c d e).totalDegree = 4 := by
  have he' : c^2+e ≠ 0 := ne_of_gt (by positivity)
  let v := (C (c^2+e) * Q^2 : PP)
  let a := -(2*c*(c*b+d)+2*e*b)
  let k := (c*b+d)^2 + e*(1+b^2)
  let u := (C a * Q + C k : PP)
  have hvh : v.IsHomogeneous 4 := (isHomogeneous_C ..).mul (Q_hom.pow 2)
  have hvn : v ≠ 0 := mul_ne_zero (by simpa only [ne_eq, C_eq_zero] using he') (pow_ne_zero _ Q_ne)
  have hd : v.totalDegree = 4 := hvh.totalDegree hvn
  have hl : u.totalDegree < v.totalDegree := by
    have h₁ := totalDegree_add (C a * Q) (C k)
    have h₂ := totalDegree_mul (C a) Q
    simp only [totalDegree_C, Q_hom.totalDegree Q_ne] at h₁ h₂
    dsimp only [u]
    omega
  have hexp : reg b c d e = v + u := by
    dsimp only [reg,aff,S,v,u,a,k]
    simp only [map_add,map_mul,map_pow,map_neg,map_ofNat,map_one]
    ring
  rw [hexp,totalDegree_add_eq_left_of_totalDegree_lt hl,hd]

theorem exact_denP (b : ℝ) (j : Fin L) : (F.denP b j).totalDegree = 6 := by
  let a := ang F.lam (Real.cos (F.phase j)) (Real.sin (F.phase j))
  let r := reg b (F.g j).c (F.g j).d F.eps
  have ha : a ≠ 0 := ang_ne F.lam_pos _ _
  have hd : a.totalDegree = 2 := (ang_hom _ _ _).totalDegree ha
  have hr : r.totalDegree = 4 := reg_degree _ _ _ F.eps_pos
  have hn : r ≠ 0 := by intro h; simp [h] at hr
  change (a*r).totalDegree = 6
  rw [totalDegree_mul_of_isDomain ha hn, hd, hr]

theorem exact_denom (b : ℝ) : (F.denom b).totalDegree = 6*L ∧ F.denom b ≠ 0 := by
  have aux (s : Finset (Fin L)) : (∏ j ∈ s, F.denP b j).totalDegree = 6*s.card ∧
      (∏ j ∈ s, F.denP b j) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hd := F.exact_denP b j
      have hn : F.denP b j ≠ 0 := by intro he; simp [he] at hd
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
      refine ⟨?_,mul_ne_zero hn ih.2⟩
      rw [totalDegree_mul_of_isDomain hn ih.2,hd,ih.1]
      omega
  simpa [denom] using aux Finset.univ

theorem exact_spin (b : ℝ) : (F.spin b).totalDegree = 6*L+2 := by
  have ho : (C F.omega : PP) ≠ 0 := by simpa using F.omega_pos.ne'
  have ht : (C (2 : ℝ) : PP) ≠ 0 := by simp
  obtain ⟨hd,hne⟩ := F.exact_denom b
  have hc := mul_ne_zero ht Q_ne
  unfold spin clockP
  rw [totalDegree_mul_of_isDomain ho (mul_ne_zero hc hne),
    totalDegree_mul_of_isDomain hc hne, totalDegree_mul_of_isDomain ht Q_ne,
    totalDegree_C,totalDegree_C,Q_hom.totalDegree Q_ne,hd]
  omega

theorem exact_field (b : ℝ) (i : Fin 2) : (F.field b i).totalDegree = 6*L+3 := by
  have hd := F.exact_spin b
  have hn : F.spin b ≠ 0 := by intro he; simp [he] at hd
  have h (j : Fin 2) : (F.spin b * X j).totalDegree = 6*L+3 := by
    rw [totalDegree_mul_of_isDomain hn (X_ne_zero j),hd,totalDegree_X]
  have k (j : Fin 2) : (F.numer b * X j).totalDegree < 6*L+3 := by
    have h₁ := totalDegree_mul (F.numer b) (X j)
    have h₂ := F.degree_numer b
    rw [totalDegree_X] at h₁
    omega
  have aux {p q : PP} (hp : p.totalDegree = 6*L+3) (hq : q.totalDegree < 6*L+3) :
      (p-q).totalDegree = 6*L+3 := by
    have hl : (-q).totalDegree < p.totalDegree := by simpa [hp] using hq
    rw [sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt hl,hp]
  fin_cases i
  · apply aux _ (k 0)
    simpa using h 1
  · exact aux (h 0) (k 1)

end Forcing
end Thirteen
