module

public import Thirteen.OneEven.Coordinate
public import Thirteen.OneEven.Bell

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (sign)

def Big (n : ℕ) := 1000000000000 ≤ n
theorem Big.huge {n : ℕ} (h : Big n) : (1000000000000:ℝ) ≤ n := by exact_mod_cast h
theorem Big.one {n : ℕ} (h : Big n) : 1 ≤ n := by unfold Big at h; omega
theorem Big.mono {n k : ℕ} (h : Big n) (hk : n ≤ k) : Big k := h.trans hk

def relative (s : Bool) (t : ℝ) := z t / z (well s)
def dip (s : Bool) (n : ℕ) (t : ℝ) := relative s t * bell n (t-well s)

variable {s : Bool} {n : ℕ} {t : ℝ}

theorem relative_sm (s : Bool) : ContDiff ℝ 2 (relative s) := zsm.div_const _
theorem dip_sm (s : Bool) (n : ℕ) : ContDiff ℝ 2 (dip s n) :=
  (relative_sm _).mul ((bell_smooth _).comp (contDiff_id.sub contDiff_const))

theorem relative_pos (s : Bool) (ht : 0 < t) : 0 < relative s t :=
  div_pos (z_pos ht) (z_pos (well_pos s))
theorem relative_nn (s : Bool) (ht : 0 ≤ t) : 0 ≤ relative s t :=
  div_nonneg (z_nn ht) (z_pos (well_pos s)).le

theorem relative_bound (s : Bool) (ht : t ∈ Icc 0 2) : Bound (relative s) t 50000 50000 := by
  have hu : |(z (well s))⁻¹| ≤ 1024 := by
    rw [abs_of_pos (inv_pos.mpr (z_pos (well_pos s)))]
    exact (inv_le_comm₀ (z_pos (well_pos s)) (by norm_num)).mpr (by simpa using z_well s)
  exact ((z_bound ht).divc hu).mono (by norm_num) (by norm_num)

theorem relative_near (s : Bool) (ht : t ∈ Icc 0 2) :
    relative s t ≤ 1+50000*|t-well s| := by
  have he := z_lip (well_mem s) ht
  apply (div_le_iff₀ (z_pos (well_pos s))).mpr
  nlinarith [le_abs_self (z t-z (well s)),abs_nonneg (t-well s),z_well s]

theorem well_dist (s : Bool) (ht : t ∈ Icc 0 2) : |t-well s| < 64 := by
  have he := well_mem s
  rw [abs_lt]
  constructor <;> linarith [he.1,he.2,ht.1,ht.2]

@[simp] theorem dip_well (s : Bool) (n : ℕ) : dip s n (well s) = 1 := by
  simp [dip,relative,(z_pos (well_pos s)).ne']
@[simp] theorem dip_zero (s : Bool) (n : ℕ) : dip s n 0 = 0 := by simp [dip,relative]

theorem dip_pos (s : Bool) (n : ℕ) (ht : t ∈ Ioc 0 2) : 0 < dip s n t :=
  mul_pos (relative_pos s ht.1) (bell_pos _ (well_dist s ⟨ht.1.le,ht.2⟩))

theorem dip_range (s : Bool) (hn : Big n) (ht : t ∈ Icc 0 2) :
    dip s n t ∈ Icc 0 (101/100) := by
  have h := (well_dist s ht).le
  have hb := bell_range n h
  have hd := bell_decay n h
  have he := mul_le_mul_of_nonneg_right (relative_near s ht) hb.1
  have hi : bell n (t-well s)*|t-well s| ≤ 1/5000000 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by linarith [hn.huge])
    linarith [hn.huge]
  unfold dip
  exact ⟨mul_nonneg (relative_nn s ht.1) hb.1,by linarith [hb.2]⟩

theorem dip_decay (s : Bool) (n : ℕ) (ht : t ∈ Icc 0 2) :
    dip s n t*((n:ℝ)*|t-well s|) ≤ 3200000 := by
  have he := mul_le_mul_of_nonneg_left (bell_decay n (well_dist s ht).le) (relative_nn s ht.1)
  have hh := (le_abs_self _).trans (relative_bound s ht).value
  unfold dip
  linarith

theorem dip_small (ht : t ∈ Icc 0 2) (h : 3200000000 ≤ (n:ℝ)*|t-well s|) :
    dip s n t ≤ 1/1000 := by
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*|t-well s| by linarith)
  linarith [dip_decay s n ht]

theorem dip_bound (s : Bool) (hn : Big n) (ht : t ∈ Icc 0 2) :
    Bound (dip s n) t 2 (100000*n) := by
  have hd := (relative_bound s ht).mul (bell_shift hn.one (well_dist s ht).le)
  have hv := dip_range s hn ht
  exact hd.relax (by change |dip s n t| ≤ _; rw [abs_of_nonneg hv.1]; linarith [hv.2])
    (by linarith [hn.huge])

theorem dip_far (hn : Big n) (ht : t ∈ Icc 0 2) {k : ℝ}
    (hk : 1 ≤ k) (h : 1 ≤ k*|t-well s|) : Bound (dip s n) t 2 (250000*k) := by
  let g := fun x => bell n (x-well s)
  have he : |deriv (bell n) (t-well s)| ≤ 4*k := by
    have h₁ := mul_le_mul_of_nonneg_left (bell_far hn.one (well_dist s ht).le) (by linarith : 0 ≤ k)
    have h₂ := mul_le_mul_of_nonneg_left h (abs_nonneg (deriv (bell n) (t-well s)))
    linarith
  have hh := bell_shift hn.one (well_dist s ht).le
  have hb : Bound g t 1 (4*k) := by
    have hd := (bell_d n (t-well s)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (well s))
    exact Bound.ofd hd hh.value (by simpa using he)
  exact ((relative_bound s ht).mul hb).relax (dip_bound s hn ht).value (by linarith)

end Thirteen.Classic.OneEven
