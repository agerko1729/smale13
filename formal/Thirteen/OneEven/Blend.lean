module

public import Thirteen.OneEven.Dip
public import Thirteen.OneEven.Cost

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (sign)

def height (s : Bool) (a : ℝ) := (7-2*sign s*a)/20
def width (s : Bool) (b : ℝ) := (1+sign s*Real.sin (b*Real.pi/2))/2

theorem height_range (s : Bool) {r : ℝ} (h : r ∈ Icc (-1) 1) :
    height s r ∈ Icc (1/4) (9/20) := by
  cases s <;> unfold height <;> simp only [Wells.sign_true,Wells.sign_false,mem_Icc]
  all_goals constructor <;> linarith [h.1,h.2]

theorem width_range (s : Bool) (r : ℝ) : width s r ∈ Icc 0 1 := by
  have he := Real.neg_one_le_sin (r*Real.pi/2)
  have he' := Real.sin_le_one (r*Real.pi/2)
  unfold width
  cases s <;> simp only [Wells.sign_true,Wells.sign_false,mem_Icc]
  all_goals constructor <;> linarith

@[simp] theorem width_on (s : Bool) : width s (sign s) = 1 := by
  cases s <;> norm_num [width,neg_div,Real.sin_pi_div_two]
@[simp] theorem width_off (s : Bool) : width (!s) (sign s) = 0 := by
  cases s <;> norm_num [width,neg_div,Real.sin_pi_div_two]

def blend (s : Bool) (n : ℕ) (r t : ℝ) :=
  width s r*dip s (n^12) t + (1-width s r)*dip s n t

theorem Big.twelve {n : ℕ} (h : Big n) : Big (n^12) :=
  h.mono (Nat.le_self_pow (by decide) _)

variable {t : ℝ} {n : ℕ} (s : Bool)

theorem blend_sm (n : ℕ) : ContDiff ℝ 2 (Function.uncurry (blend s n)) := by
  have hw : ContDiff ℝ 2 (fun x : ℝ × ℝ => width s x.1) := by unfold width; fun_prop
  exact (hw.mul ((dip_sm s _).comp contDiff_snd)).add
    ((contDiff_const.sub hw).mul ((dip_sm s n).comp contDiff_snd))

theorem blend_le (r : ℝ) {c : ℝ} (h : dip s n t ≤ c) (h' : dip s (n^12) t ≤ c) :
    blend s n r t ≤ c := by
  have hr := width_range s r
  unfold blend
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr.2),mul_le_mul_of_nonneg_left h' hr.1]

theorem blend_pos (n : ℕ) (r : ℝ) (ht : t ∈ Ioc 0 2) : 0 < blend s n r t := by
  have he := width_range s r
  unfold blend
  rcases he.1.eq_or_lt with hh | hh
  · rw [← hh]; simpa using dip_pos s n ht
  · exact add_pos_of_pos_of_nonneg (mul_pos hh (dip_pos _ _ ht))
      (mul_nonneg (sub_nonneg.mpr he.2) (dip_pos _ _ ht).le)

@[simp] theorem blend_zero (n : ℕ) (r : ℝ) : blend s n r 0 = 0 := by simp [blend]
@[simp] theorem blend_well (n : ℕ) (r : ℝ) : blend s n r (well s) = 1 := by simp [blend]
@[simp] theorem blend_on (n : ℕ) (t : ℝ) : blend s n (sign s) t = dip s (n^12) t := by simp [blend]
@[simp] theorem blend_off (n : ℕ) (t : ℝ) : blend (!s) n (sign s) t = dip (!s) n t := by simp [blend]

theorem blend_nn (n : ℕ) (r : ℝ) (ht : t ∈ Icc 0 2) : 0 ≤ blend s n r t := by
  rcases ht.1.eq_or_lt with rfl | ht'
  · rw [blend_zero]
  · exact (blend_pos s n r ⟨ht',ht.2⟩).le

theorem blend_range (hn : Big n) (r : ℝ) (ht : t ∈ Icc 0 2) :
    blend s n r t ∈ Icc 0 (101/100) :=
  ⟨blend_nn s n r ht,blend_le s r (dip_range s hn ht).2 (dip_range s hn.twelve ht).2⟩

theorem blend_opposite (hn : Big n) (r : ℝ) : blend (!s) n r (well s) ≤ 1/1000 := by
  have h (k : ℕ) (hk : Big k) : dip (!s) k (well s) ≤ 1/1000 := by
    apply dip_small (well_mem s)
    nlinarith [well_gap s,hk.huge]
  exact blend_le _ _ (h n hn) (h _ hn.twelve)

def bias (s : Bool) (n : ℕ) (y : Knobs) (t : ℝ) :=
  height s y.1*blend s n y.2 t - height (!s) y.1*blend (!s) n y.2 t

@[simp] theorem bias_flip (n : ℕ) (y : Knobs) (t : ℝ) : bias (!s) n y t = -bias s n y t := by
  simp [bias]

theorem bias_sm (n : ℕ) : ContDiff ℝ 2 (Function.uncurry (bias s n)) := by
  have h (u : Bool) : ContDiff ℝ 2 (fun x : Knobs × ℝ => height u x.1.1 * blend u n x.1.2 x.2) := by
    have hu : ContDiff ℝ 2 (fun x : Knobs × ℝ => height u x.1.1) := by unfold height; fun_prop
    have ha : ContDiff ℝ 2 (fun x : Knobs × ℝ => (x.1.2,x.2)) := by fun_prop
    have hb := (blend_sm u n).comp ha
    change ContDiff ℝ 2 (fun x : Knobs × ℝ => blend u n x.1.2 x.2) at hb
    exact hu.mul hb
  exact (h s).sub (h (!s))

theorem bias_bound (hn : Big n) {y : Knobs} (hy : y ∈ Knobs.square 1) (ht : t ∈ Icc 0 2) :
    |bias s n y t| ≤ 46/100 := by
  have H (r : Bool) : height r y.1*blend r n y.2 t ∈ Icc 0 (46/100) := by
    have h₁ := height_range r hy.1
    have h₂ := blend_range r hn y.2 ht
    constructor <;> nlinarith [h₁.1,h₁.2,h₂.1,h₂.2]
  rw [abs_le]
  unfold bias
  constructor <;> linarith [(H s).1,(H s).2,(H (!s)).1,(H (!s)).2]

end Thirteen.Classic.OneEven
