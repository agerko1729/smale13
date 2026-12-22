module

public import Thirteen.OneEven.Dip

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)

def block (p : ℕ) (c d x : ℝ) := bell p (x-d)*((x-c)/(c-d))^2
def shield (p : ℕ) (c d x : ℝ) := (1-block p c d x)^2

variable {p : ℕ} {x c d : ℝ}
theorem sub_bound (hx : |x| ≤ 32) (hc : |c| ≤ 32) : |x-c| ≤ 64 :=
  le_trans (abs_sub _ _) (by linarith)

theorem shield_sm (p : ℕ) (c d : ℝ) : ContDiff ℝ 2 (shield p c d) := by
  unfold shield block bell core
  fun_prop

@[simp] theorem shield_self (p : ℕ) (c d : ℝ) : shield p c d c = 1 := by simp [shield,block]
theorem shield_zero (p : ℕ) (h : c ≠ d) : shield p c d d = 0 := by
  have : (d-c)/(c-d) = -1 := by apply (div_eq_iff (sub_ne_zero.mpr h)).mpr; ring
  simp [shield,block,this]

theorem block_range (hp : Big p) (hx : |x| ≤ 32) (hd : |d| ≤ 32) (h : 1/20 ≤ |c-d|) :
    block p c d x ∈ Icc 0 2 := by
  have hh := sub_bound hx hd
  have hk := bell_range p hh
  have ht : (1/400:ℝ) ≤ (c-d)^2 := by nlinarith [sq_abs (c-d)]
  have hv : 0 < (c-d)^2 := by linarith
  have hs : 4096 ≤ (p:ℝ)^2*(c-d)^2 := by
    have h₁ : (4096000:ℝ) ≤ (p:ℝ)^2 := by nlinarith [hp.huge]
    nlinarith only [h₁,ht]
  have he := bell_dilute p hh
  have he' := mul_le_mul_of_nonneg_right (bell_low p hh)
    (show 0 ≤ 1+(p:ℝ)^2*(x-d)^2/4096 by positivity)
  have he'' := mul_le_mul_of_nonneg_right (he'.trans he) hv.le
  have hb := mul_le_mul_of_nonneg_left hs (mul_nonneg hk.1 (sq_nonneg (x-d)))
  have hb' : (x-c)^2 ≤ 2*(x-d)^2+2*(c-d)^2 := by nlinarith [sq_nonneg (x+c-2*d)]
  refine ⟨mul_nonneg hk.1 (sq_nonneg _),?_⟩
  unfold block
  rw [div_pow,←mul_div_assoc,div_le_iff₀ hv]
  linarith only [he'',hb,mul_le_mul_of_nonneg_left hb' hk.1]

theorem shield_bound (hp : Big p) (hx : |x| ≤ 32) (hc : |c| ≤ 32)
    (hd : |d| ≤ 32) (h : 1/20 ≤ |c-d|) : Bound (shield p c d) x 1 (10000000*p) := by
  have he : |(c-d)⁻¹| ≤ 20 := by
    rw [abs_inv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using h)
  have hh : Bound (fun t => t-c) x 64 1 :=
    Bound.ofd ((hasDerivAt_id' _).sub_const c) (sub_bound hx hc) (by norm_num)
  have hv := hh.divc he
  have hk := (bell_shift hp.one (sub_bound hx hd)).mul (hv.mul hv)
  have hh' : Bound (block p c d) x 2000000 (5000000*p) := by
    simp only [←pow_two] at hk
    exact hk.mono (by norm_num) (by linarith [hp.huge])
  have hr := block_range hp hx hd h
  exact ((hh'.one_sub hr.1 hr.2).pow 2).mono le_rfl (by push_cast; linarith)

end Thirteen.Classic.OneEven
