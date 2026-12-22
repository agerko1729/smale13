module

public import Thirteen.Lie.Integral

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Classic Polynomial
namespace Stage

/-- Parameters of the monomial wells. -/
structure Well where
  q : ℕ
  k : ℕ
  qEven : Even q
  kEven : Even k
  small : k + 2 ≤ q

variable (W : Well)

theorem two : 2 ≤ W.q := by have := W.small; omega
theorem qne : (W.q : ℝ) ≠ 0 := by have := two W; exact_mod_cast (by omega : W.q ≠ 0)

def profile (a : ℝ) : Polynomial ℝ := X^W.q + C a * X^W.k

theorem profile_eval (a x : ℝ) : (profile W a).eval x = x^W.q + a*x^W.k := by
  simp [profile]

theorem profile_degree (a : ℝ) : (profile W a).natDegree ≤ W.q := by
  apply natDegree_add_le_of_degree_le (by simp)
  apply (natDegree_C_mul_le _ _).trans
  simp only [natDegree_X_pow]
  have := W.small
  omega

theorem tail_bound (x : ℝ) : x^2 ≤ 1+x^W.q := by
  have h := W.qEven.pow_nonneg x
  by_cases e : |x| ≤ 1
  · nlinarith [(abs_le.mp e).1, (abs_le.mp e).2]
  calc
    _ = |x|^2 := (sq_abs x).symm
    _ ≤ |x|^W.q := pow_le_pow_right₀ (le_of_not_ge e) (two W)
    _ ≤ 1 + x^W.q := by rw [← abs_pow,abs_of_nonneg h]; linarith

def letter (t a : ℝ) (ht : 0 < t) (ha : 0 ≤ a) : Letter where
  Q := profile W a
  c := t
  hc := ht
  nonneg x := by
    rw [profile_eval]
    exact add_nonneg (W.qEven.pow_nonneg x) (mul_nonneg ha (W.kEven.pow_nonneg x))
  tail := by
    refine ⟨1,by norm_num,fun x => ?_⟩
    rw [profile_eval,one_mul]
    linarith [tail_bound W x,mul_nonneg ha (W.kEven.pow_nonneg x)]

def program (a : ℝ) (ha : 0 ≤ a) (t : ℝ) : List Letter :=
  if h : 0 < t then [letter W t (t*a) h (mul_nonneg h.le ha)] else []

theorem program_fits (a : ℝ) (ha : 0 ≤ a) {Q : ℕ} (hq : W.q ≤ Q) (t : ℝ) :
    Fits Q 1 (program W a ha t) := by
  unfold program
  split
  · simpa [Fits,letter] using (profile_degree W (t*a)).trans hq
  · simp [Fits]


open Real

def norm (v : ℝ) := (cos v)^W.q + (sin v)^W.q

theorem norm_pos (v : ℝ) : 0 < norm W v := by
  unfold norm
  by_cases hc : cos v = 0
  · have h : sin v ≠ 0 := by intro e; simpa [hc,e] using sin_sq_add_cos_sq v
    exact add_pos_of_nonneg_of_pos (W.qEven.pow_nonneg _) (W.qEven.pow_pos h)
  · exact add_pos_of_pos_of_nonneg (W.qEven.pow_pos hc) (W.qEven.pow_nonneg _)

theorem norm_cont : Continuous (norm W) :=
  (continuous_cos.pow _).add (continuous_sin.pow _)

def A : E := ⟨fun v => (cos v)^(W.q-2) / norm W v, by
  apply Continuous.div <;> try fun_prop
  · exact (norm_cont W).comp continuous_subtype_val
  · exact fun v => (norm_pos W v).ne'⟩

def B : E := ⟨fun v => (cos v)^W.q / norm W v, by
  apply Continuous.div <;> try fun_prop
  · exact (norm_cont W).comp continuous_subtype_val
  · exact fun v => (norm_pos W v).ne'⟩

def Cw : E := ⟨fun v => (sin v)^W.k * (cos v)^(W.q-W.k) / norm W v, by
  apply Continuous.div <;> try fun_prop
  · exact (norm_cont W).comp continuous_subtype_val
  · exact fun v => (norm_pos W v).ne'⟩

def point (v : ℝ) : I :=
  ⟨arctan v,(neg_pi_div_two_lt_arctan v).le,(arctan_lt_pi_div_two v).le⟩

theorem B_pos (v : ℝ) : 0 < B W (point v) :=
  div_pos (pow_pos (cos_arctan_pos v) _) (norm_pos _ _)

theorem product_pos : 0 < outlet (A W) (Cw W) := by
  apply outlet_pos
  · intro t
    have h : 0 ≤ cos t := cos_nonneg_of_mem_Icc t.property
    have k := W.kEven.pow_nonneg (sin t)
    have e := norm_pos W t
    unfold A Cw
    dsimp
    positivity
  · refine ⟨point 1, ?_⟩
    have h := cos_arctan_pos 1
    have k : 0 < sin (arctan 1) := by rw [sin_arctan]; positivity
    have e := norm_pos W (arctan 1)
    unfold A Cw point
    dsimp
    positivity


theorem sin_point (v : ℝ) : sin (arctan v) = v*cos (arctan v) := by
  rw [sin_arctan,cos_arctan]
  ring

theorem B_point (v : ℝ) : B W (point v) * (1+v^W.q) = 1 := by
  change cos (arctan v)^W.q / norm W (arctan v) * _ = 1
  rw [div_mul_eq_mul_div,div_eq_one_iff_eq (norm_pos W _).ne']
  simp only [norm,sin_point,mul_pow]
  ring

theorem C_point (v : ℝ) : Cw W (point v) = B W (point v) * v^W.k := by
  change sin (arctan v)^W.k * cos (arctan v)^(W.q-W.k) / norm W (arctan v) =
    cos (arctan v)^W.q / norm W (arctan v) * v^W.k
  rw [sin_point,mul_pow,mul_assoc,←pow_add,
    show W.k+(W.q-W.k)=W.q by have := W.small; omega]
  ring

theorem A_point (v : ℝ) : A W (point v) = B W (point v) * (1+v^2) := by
  change cos (arctan v)^(W.q-2) / norm W (arctan v) =
    cos (arctan v)^W.q / norm W (arctan v) * (1+v^2)
  have e := sin_sq_add_cos_sq (arctan v)
  rw [sin_point] at e
  have e' : cos (arctan v)^W.q = cos (arctan v)^(W.q-2) * cos (arctan v)^2 := by
    rw [←pow_add, Nat.sub_add_cancel (two W)]
  rw [e']
  linear_combination -cos (arctan v)^(W.q-2) / norm W (arctan v) * e

/-- Scaling exponents for the width and the perturbing monomial. -/
def alpha := -2+1/(W.q:ℝ)
def beta := -1+(W.k:ℝ)/W.q
def zoom (x : ℝ) := exp (-x/W.q)

theorem zoom_pos (x : ℝ) : 0 < zoom W x := exp_pos _

theorem zoom_q (x : ℝ) : (zoom W x)^W.q = (exp x)⁻¹ := by
  rw [zoom,← exp_nat_mul,←exp_neg]
  congr 1
  field_simp [qne W]

theorem zoom_k (x : ℝ) : Sums.mode (beta W) x * (zoom W x)^W.k = (exp x)⁻¹ := by
  rw [Sums.mode,zoom,← exp_nat_mul,← exp_add,← exp_neg,beta]
  congr 1
  ring

theorem zoom_alpha (x : ℝ) : exp x * Sums.mode (alpha W) x * zoom W x = (exp x)⁻¹ := by
  rw [Sums.mode,zoom,←exp_add,←exp_add,←exp_neg,alpha]
  congr 1
  ring

end Stage

end
end Thirteen.Lie
