module

public import Thirteen.OneEven.Bound
public import Thirteen.Tuning.Tracking

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)

@[simp] theorem sign_flip (s : Bool) : sign (!s) = -sign s := by cases s <;> norm_num
@[simp] theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num

def z (t : ℝ) := Wells.xp 5 t
theorem zsm : ContDiff ℝ 2 z := Wells.xp_smooth (by norm_num)
theorem z_eq {t : ℝ} (ht : 0 ≤ t) : z t = Real.sqrt (2*t)^5 := Wells.xp_eq 5 ht
theorem z_pos {t : ℝ} (ht : 0 < t) : 0 < z t := Wells.xp_pos 5 ht
theorem z_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ z t := by rw [z_eq ht]; positivity
@[simp] theorem z_zero : z 0 = 0 := by simp [z_eq le_rfl]
@[simp] theorem z_half : z (1/2) = 1 := by norm_num [z_eq]

theorem zd (t : ℝ) : HasDerivAt z (5*Wells.xp 3 t) t := by
  have h := ((hasDerivAt_id' t).const_mul 2).rpow_const (p := (5:ℝ)/2) (by right; norm_num)
  refine h.congr_deriv ?_
  unfold Wells.xp
  norm_num

theorem z_bound {t : ℝ} (ht : t ∈ Icc 0 2) : Bound z t 32 40 := by
  have hs : Real.sqrt (2*t) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [ht.2]⟩
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg (2*t)) hs
  refine Bound.ofd (zd t) ?_ ?_
  · rw [abs_of_nonneg (z_nn ht.1),z_eq ht.1]
    convert he 5 using 1; norm_num
  · rw [Wells.xp_eq 3 ht.1,abs_of_nonneg (by positivity)]
    linarith [he 3]

theorem z_mono : StrictMonoOn z (Ici 0) := by
  intro x hx y hy h
  rw [z_eq hx,z_eq hy]
  change 0 ≤ x at hx
  gcongr

theorem z_rise {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) : b-a ≤ z b-z a := by
  have H : z a-a ≤ z b-b := by
    apply rise hab (zsm.continuous.continuousOn.sub continuousOn_id)
    intro t ht
    have h : 1 ≤ Wells.xp 3 t := by
      rw [Wells.xp_eq 3 (by linarith [ht.1])]
      apply one_le_pow₀
      apply Real.one_le_sqrt.mpr
      linarith [ht.1]
    exact ⟨_,(zd t).sub (hasDerivAt_id t),by linarith⟩
  linarith

theorem z_lip {a b : ℝ} (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2) :
    |z b-z a| ≤ 40*|b-a| := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm] using this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  apply delta_const hab zsm.continuous.continuousOn
  intro t ht
  have h := z_bound ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩
  exact ⟨_,h.df.hasDerivAt,h.slope⟩

def arg (s : Bool) (t : ℝ) := sign s*z t
theorem arg_sm (s : Bool) : ContDiff ℝ 2 (arg s) := contDiff_const.mul zsm
@[simp] theorem arg_flip (s : Bool) (t : ℝ) : arg (!s) t = -arg s t := by simp [arg]
@[simp] theorem arg_abs (s : Bool) (t : ℝ) : |arg s t| = |z t| := by simp [arg,abs_mul]
theorem arg_bound (s : Bool) {t : ℝ} (ht : t ∈ Icc 0 2) : Bound (arg s) t 32 40 := by
  unfold arg
  simpa only [one_mul] using (z_bound ht).scale (sign_abs s).le

def well (s : Bool) : ℝ := if s then 1/32 else 2/25
theorem well_rng (s : Bool) : well s ∈ Icc (1/32) (2/25) := by cases s <;> norm_num [well]
theorem well_pos (s : Bool) : 0 < well s := by linarith [(well_rng s).1]
theorem well_mem (s : Bool) : well s ∈ Icc 0 2 := ⟨(well_pos s).le,by linarith [(well_rng s).2]⟩
theorem well_gap (s : Bool) : 1/25 ≤ |well s-well (!s)| := by cases s <;> norm_num [well]
theorem z_well (s : Bool) : 1/1024 ≤ z (well s) := by
  rw [z_eq (well_pos s).le]
  cases s <;> norm_num [well]

def foot (s : Bool) : ℝ := if s then 4/5 else 5/8
def span (s : Bool) := Icc (foot s) (foot s+1/8)
def gate (s : Bool) (n i : ℕ) := foot s + Wells.gate n i
def center {n : ℕ} (i : Site n) := foot i.1 + Wells.center i.2
def cell {n : ℕ} (i : Site n) := Icc (gate i.1 n (i.2.val+1)) (gate i.1 n i.2.val)
def mark {n : ℕ} (i : Site n) := arg i.1 (center i)

theorem span_rng (s : Bool) : span s ⊆ Icc (5/8) (37/40) := by
  apply Icc_subset_Icc <;> cases s <;> norm_num [foot]

variable {n : ℕ}
theorem cell_sub (i : Site n) : cell i ⊆ span i.1 :=
  Icc_subset_Icc (le_add_of_nonneg_right (Wells.cell_bounds i.2).1)
    (add_le_add_right (Wells.cell_bounds i.2).2 _)

theorem center_inner (i : Site n) :
    center i ∈ Ioo (gate i.1 n (i.2.val+1)) (gate i.1 n i.2.val) :=
  ⟨add_lt_add_right (Wells.center_inner i.2).1 _,add_lt_add_right (Wells.center_inner i.2).2 _⟩

theorem center_span (i : Site n) : center i ∈ Ioo (foot i.1) (foot i.1+1/8) :=
  ⟨lt_add_of_pos_right _ (Wells.center_bounds i.2).1,add_lt_add_right (Wells.center_bounds i.2).2 _⟩

theorem center_rng (i : Site n) : center i ∈ Icc (5/8) (37/40) :=
  span_rng _ ⟨(center_span i).1.le,(center_span i).2.le⟩

theorem center_mem (i : Site n) : center i ∈ Icc 0 2 :=
  ⟨by linarith [(center_rng i).1], by linarith [(center_rng i).2]⟩

theorem mark_bound (i : Site n) : |mark i| ≤ 32 := (arg_bound _ (center_mem i)).value
theorem mark_large (i : Site n) : 9/8 ≤ |mark i| := by
  rw [mark,arg_abs,abs_of_nonneg (z_nn (center_mem i).1)]
  have h := z_rise le_rfl (show 1/2 ≤ center i by linarith [(center_rng i).1])
  linarith [z_half,(center_rng i).1]

theorem arg_eq_mark {s : Bool} {i : Site n} {t : ℝ} (ht : 0 ≤ t)
    (h : arg s t = mark i) : s = i.1 ∧ t = center i := by
  have he := congrArg abs h
  rw [mark,arg_abs,arg_abs,abs_of_nonneg (z_nn ht),abs_of_nonneg (z_nn (center_mem i).1)] at he
  have ht' := z_mono.injOn ht (center_mem i).1 he
  subst t
  refine ⟨?_,rfl⟩
  have hp := z_pos (show 0 < center i by linarith [(center_rng i).1])
  unfold mark arg at h
  cases s <;> cases hs : i.1 <;> simp [hs] at h ⊢ <;> linarith

theorem cell_unique {i j : Site n} {t : ℝ} (ht : t ∈ cell i) (he : arg i.1 t = mark j) : j = i := by
  have ht' := span_rng _ (cell_sub i ht)
  obtain ⟨hs,rfl⟩ := arg_eq_mark (by linarith [ht'.1]) he
  apply Prod.ext hs.symm
  apply Wells.cell_unique
  simpa only [cell,gate,center,hs,mem_Icc,add_le_add_iff_left,Wells.cell] using ht

theorem mark_inj : Function.Injective (mark (n := n)) := by
  intro i j h
  exact (cell_unique (i := i) ⟨(center_inner i).1.le,(center_inner i).2.le⟩ h).symm

theorem mark_gap (i j : Site n) : 1/20 ≤ |mark i+mark j| := by
  have hi := (center_span i)
  have hj := (center_span j)
  have h₁ := mark_large i
  have h₂ := mark_large j
  rw [mark,arg_abs,abs_of_nonneg (z_nn (center_mem _).1)] at h₁ h₂
  unfold mark arg
  cases hi' : i.1 <;> cases hj' : j.1 <;> simp [hi',hj',foot] at hi hj ⊢
  · linarith [neg_le_abs (-z (center i) + -z (center j))]
  · have h := z_rise (a := center i) (b := center j) (by linarith [hi.1]) (by linarith [hi.2,hj.1])
    linarith [le_abs_self (-z (center i)+z (center j)),hi.2,hj.1]
  · have h := z_rise (a := center j) (b := center i) (by linarith [hj.1]) (by linarith [hj.2,hi.1])
    linarith [le_abs_self (z (center i)+ -z (center j)),hj.2,hi.1]
  · linarith [le_abs_self (z (center i) + z (center j))]

theorem peak_gap (i : Site n) (s : Bool) : 1/20 ≤ |mark i-arg s 1| := by
  have h := z_rise (a := center i) (b := 1) (by linarith [(center_rng i).1]) (by linarith [(center_rng i).2])
  have H := abs_sub_abs_le_abs_sub (arg s 1) (mark i)
  rw [abs_sub_comm,mark,arg_abs,arg_abs,abs_of_nonneg (z_nn (center_mem i).1),
    abs_of_nonneg (z_nn zero_le_one)] at H
  unfold mark
  linarith [(center_rng i).2]

end Thirteen.Classic.OneEven
