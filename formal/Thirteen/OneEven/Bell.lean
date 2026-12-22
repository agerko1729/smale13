module

public import Thirteen.OneEven.Bound

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology

private theorem dilution {u : ℝ} (_h : 0 ≤ u) (h' : u ≤ 1) (n : ℕ) :
    (1-u)^n*(1+n*u) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_add,Nat.cast_one]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr h') _)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]

def core (x : ℝ) := 1-x^2/4096
def bell (n : ℕ) (x : ℝ) := core x^(n^2+1)

theorem core_range {x : ℝ} (h : |x| ≤ 64) : core x ∈ Icc 0 1 := by
  rw [abs_le] at h
  unfold core
  constructor <;> nlinarith [h.1,h.2]

theorem bell_range (n : ℕ) {x : ℝ} (h : |x| ≤ 64) : bell n x ∈ Icc 0 1 :=
  ⟨pow_nonneg (core_range h).1 _,pow_le_one₀ (core_range h).1 (core_range h).2⟩

theorem bell_pos (n : ℕ) {x : ℝ} (h : |x| < 64) : 0 < bell n x := by
  apply pow_pos
  rw [abs_lt] at h
  unfold core
  nlinarith [h.1,h.2]

theorem bell_lt (n : ℕ) {x : ℝ} (h : |x| ≤ 64) (hx : x ≠ 0) : bell n x < 1 := by
  apply pow_lt_one₀ (core_range h).1 _ (by omega)
  unfold core
  nlinarith [sq_pos_of_ne_zero hx]

@[simp] theorem bell_zero (n : ℕ) : bell n 0 = 1 := by simp [bell,core]
@[simp] theorem bell_neg (n : ℕ) (x : ℝ) : bell n (-x) = bell n x := by simp [bell,core]
theorem bell_smooth (n : ℕ) : ContDiff ℝ 2 (bell n) := by unfold bell core; fun_prop

theorem bell_low (n : ℕ) {x : ℝ} (h : |x| ≤ 64) : bell n x ≤ core x^(n^2) := by
  unfold bell
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (core_range h).1 _) (core_range h).2

theorem bell_dilute (n : ℕ) {x : ℝ} (h : |x| ≤ 64) :
    core x^(n^2)*(1+(n:ℝ)^2*x^2/4096) ≤ 1 := by
  have hh := dilution (u := x^2/4096) (by positivity)
    (by have := (core_range h).1; unfold core at this; linarith) (n^2)
  simpa [core,mul_div_assoc] using hh

theorem bell_quad (n : ℕ) {x : ℝ} (h : |x| ≤ 64) :
    core x^(n^2)*(n:ℝ)^2*x^2 ≤ 4096 := by
  linarith [bell_dilute n h,pow_nonneg (core_range h).1 (n^2)]

theorem bell_linear (n : ℕ) {x : ℝ} (h : |x| ≤ 64) :
    core x^(n^2)*(n:ℝ)*|x| ≤ 64 := by
  have hi := bell_dilute n h
  have hq := mul_nonneg (pow_nonneg (core_range h).1 (n^2)) (sq_nonneg ((n:ℝ)*|x|-32))
  rw [←sq_abs x] at hi
  nlinarith only [hi,hq,pow_nonneg (core_range h).1 (n^2)]

theorem bell_decay (n : ℕ) {x : ℝ} (h : |x| ≤ 64) : bell n x*n*|x| ≤ 64 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bell_low n h) (Nat.cast_nonneg n)) (abs_nonneg _)).trans
      (bell_linear n h)

theorem bell_d (n : ℕ) (x : ℝ) :
    HasDerivAt (bell n) (-((n:ℝ)^2+1)*core x^(n^2)*x/2048) x := by
  have hc : HasDerivAt core (-x/2048) x := by
    refine ((((hasDerivAt_id' x).pow 2).div_const 4096).const_sub 1).congr_deriv ?_
    norm_num
    ring
  refine (hc.pow (n^2+1)).congr_deriv ?_
  push_cast
  ring

theorem bell_slope {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : |x| ≤ 64) :
    |deriv (bell n) x| ≤ (n:ℝ)^2 * core x^(n^2) * |x|/1024 := by
  have hp := pow_nonneg (core_range h).1 (n^2)
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [(bell_d n x).deriv,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg hp,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^2+1),abs_of_pos (by norm_num : (0:ℝ) < 2048)]
  have h₁ : (n:ℝ)^2+1 ≤ 2*n^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hp) (abs_nonneg x)]

theorem bell_bound {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : |x| ≤ 64) :
    Bound (bell n) x 1 n := by
  refine ⟨(bell_d n x).differentiableAt,by rw [abs_of_nonneg (bell_range n h).1]; exact (bell_range n h).2,?_⟩
  have he := mul_le_mul_of_nonneg_left (bell_linear n h) (Nat.cast_nonneg (α := ℝ) n)
  linarith [bell_slope hn h]

theorem bell_far {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : |x| ≤ 64) :
    |deriv (bell n) x| * |x| ≤ 4 := by
  have he := mul_le_mul_of_nonneg_right (bell_slope hn h) (abs_nonneg x)
  have hk := bell_quad n h
  rw [←sq_abs x] at hk
  linarith

theorem bell_quadratic (n : ℕ) {x : ℝ} (h : |x| ≤ 64) :
    bell n x*n^2*x^2 ≤ 4096 := by
  apply le_trans _ (bell_quad n h)
  gcongr
  exact bell_low n h

theorem bell_at_le (n : ℕ) {x v : ℝ} (h : |x| ≤ 64) (hv : 0 ≤ v) (hx : v ≤ n*|x|) :
    bell n x*v^2 ≤ 4096 := by
  calc
    _ ≤ bell n x * ((n:ℝ)*|x|)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hx _) (bell_range n h).1
    _ ≤ _ := by simpa [mul_pow,sq_abs,mul_assoc] using bell_quadratic n h

theorem bell_shift {n : ℕ} (hn : 1 ≤ n) {t a : ℝ} (h : |t-a| ≤ 64) :
    Bound (fun t => bell n (t-a)) t 1 n := by
  have hd : Bound (fun t => t-a) t 64 1 := Bound.ofd ((hasDerivAt_id' _).sub_const a) h (by simp)
  simpa only [mul_one] using Bound.comp (g := fun x => x-a) (bell_bound hn h) hd

end Thirteen.Classic.OneEven
