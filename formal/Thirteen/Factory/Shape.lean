module

public import Thirteen.Factory.Tilt
public import Thirteen.Tuning.Factory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {m n : ℕ} {f : Family} {σ : ℝ}

theorem bare_deriv (y : Knobs) (t : ℝ) :
    HasDerivAt (bare m n σ y)
      (deriv (background m n) t + σ*(y.1*deriv (tilt m n) t + y.2*deriv (lever m n) t)) t := by
  have hd := ((smooth m n).differentiable (by norm_num) t).hasDerivAt
  have hu := ((tilt_smooth m n).differentiable (by norm_num) t).hasDerivAt
  have hv := ((lever_smooth m n).differentiable (by norm_num) t).hasDerivAt
  exact hd.fun_add (((hu.const_mul y.1).fun_add (hv.const_mul y.2)).const_mul σ)

theorem profile_v (he : ∀ y, f.p (0,y) = bare m n σ y) (y : Knobs) (t : ℝ) :
    f.v (0,y) t = deriv (background m n) t +
      σ*(y.1*deriv (tilt m n) t + y.2*deriv (lever m n) t) := by
  rw [Family.v,he,(bare_deriv _ _).deriv]

theorem zero_bare (he : ∀ y, f.p (0,y) = bare m n σ y) :
    f.p (0,0) = background m n := by
  rw [he]
  funext t
  simp [bare]

theorem one_v (he : ∀ y, f.p (0,y) = bare m n σ y) (y : Knobs) : f.v (0,y) 1 = 0 := by
  rw [profile_v he,(tilt_one_d m n).deriv,(lever_one_d m n).deriv,
    (bg_deriv m n (t := 1) (by norm_num)).deriv,rate_zero]
  ring

theorem summit_v (he : ∀ y, f.p (0,y) = bare m n σ y) (y : Knobs) :
    f.v (0,y) (summit m n) = 1 := by
  have h : 1/8 ≤ summit m n := by linarith [(summit_bounds m n).1]
  rw [profile_v he,(tilt_summit_d m n).deriv,(lever_summit_d m n).deriv,
    (bg_deriv m n h).deriv,rate_summit]
  ring

private theorem pos_near {g : Param → ℝ → ℝ} {a b : ℝ}
    (hg : Continuous (Function.uncurry g)) (hpos : ∀ t ∈ Icc a b, 0 < g (0,0) t) :
    ∀ᶠ y : Knobs in 𝓝 0, ∀ t ∈ Icc a b, 0 < g (0,y) t := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have h : Continuous (fun z : Knobs × ℝ => g (0,z.1) z.2) :=
    hg.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  exact continuousAt_const.eventually_lt h.continuousAt (hpos t ht)

theorem shape_near (he : ∀ y, f.p (0,y) = bare m n σ y) :
    ∀ᶠ y : Knobs in 𝓝 0, Shape f y (summit m n) := by
  have hb := summit_bounds m n
  have hz := zero_bare he
  have hpos : 0 < f.w (0,0) 1 := by
    rw [Family.w,Family.v,hz]
    exact second_pos m n ⟨le_rfl,hb.1.le⟩
  have hN := continuousAt_const.eventually_lt (f.wc (0,0)).continuousAt hpos
  obtain ⟨d,hd,hdd⟩ := Metric.eventually_nhds_iff.mp hN
  let e := min (d/2) (1/2)
  have hp : 0 < e := by unfold e; positivity
  have hs : e < d := (min_le_left _ _).trans_lt (by linarith)
  have hl : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc : ∀ᶠ y : Knobs in 𝓝 0, ∀ t ∈ Icc (1-e) (1+e), 0 < f.w (0,y) t := by
    apply pos_near f.smooth_w
    intro t ht
    apply hdd
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hu : ∀ᶠ y : Knobs in 𝓝 0, ∀ t ∈ Icc (1+e) 2, 0 < f.v (0,y) t := by
    apply pos_near f.smooth_v.continuous
    intro t ht
    rw [Family.v,hz,(bg_deriv m n (t := t) (by linarith [ht.1])).deriv]
    exact rate_pos m n (by linarith [ht.1])
  have hv : ∀ᶠ y : Knobs in 𝓝 0, ∀ t ∈ Icc 0 (1-e), 0 < f.p (0,y) t - f.p (0,y) 1 := by
    apply pos_near (g := fun q t => f.p q t - f.p q 1)
      (f.smooth.continuous.sub (f.smooth.continuous.comp (continuous_fst.prodMk continuous_const)))
    intro t ht
    rw [hz]
    exact sub_pos.mpr (minimum m n ⟨ht.1,by linarith [ht.2]⟩)
  filter_upwards [hc,hu,hv] with y hc' hu' hv'
  have hv0 := one_v he y
  have hi : (1:ℝ) ∈ Icc (1-e) (1+e) := by constructor <;> linarith
  have hm : MonotoneOn (f.v (0,y)) (Icc (1-e) (1+e)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (f.vc _).continuous.continuousOn
      ((f.vc _).differentiable one_ne_zero).differentiableOn
    exact fun t ht => (hc' t (interior_subset ht)).le
  have ha : AntitoneOn (f.p (0,y)) (Icc (1-e) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (f.pc _).continuous.continuousOn
      ((f.pc _).differentiable (by norm_num)).differentiableOn
    intro t ht
    have h := interior_subset ht
    exact (hm ⟨h.1,h.2.trans hi.2⟩ hi h.2).trans_eq hv0
  have hh : MonotoneOn (f.p (0,y)) (Icc 1 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (f.pc _).continuous.continuousOn
      ((f.pc _).differentiable (by norm_num)).differentiableOn
    intro t ht
    have h := interior_subset ht
    rcases le_total t (1+e) with h'|h'
    · exact hv0.symm.trans_le (hm hi ⟨hi.1.trans h.1,h'⟩ h.1)
    · exact (hu' t ⟨h',h.2⟩).le
  refine ⟨hb.1,by linarith [hb.2],sub_pos.mp (hv' 0 ⟨le_rfl,by linarith⟩),?_,hh,summit_v he y⟩
  intro t ht
  rcases le_total t (1-e) with h'|h'
  · exact (sub_pos.mp (hv' _ ⟨ht.1,h'⟩)).le
  · exact ha ⟨h',ht.2⟩ ⟨hi.1,le_rfl⟩ ht.2

end Wells

namespace Wells
variable {m n : ℕ}

/-- Varying the second tilt has nonzero first variation of the action. -/
theorem lever_action (m n : ℕ) :
    (∫ t in (1:ℝ)..(summit m n), deriv (background m n) t * deriv (lever m n) t) < 0 := by
  let B := summit m n
  have hB := summit_bounds m n
  have hB' : 1 < B := hB.1
  have hd : ContDiff ℝ 1 (deriv (background m n)) := by
    apply ContDiff.deriv'
    convert smooth m n using 1
    norm_num
  have hdd := hd.continuous_deriv le_rfl
  have hl := lever_smooth m n
  have hp : 0 < ∫ t in (1:ℝ)..B, deriv (deriv (background m n)) t * lever m n t := by
    apply intervalIntegral.integral_pos hB' (hdd.mul hl.continuous).continuousOn
    · intro t ht
      exact mul_nonneg (second_pos m n (Ioc_subset_Icc_self ht)).le
        (mul_nonneg (tilt_nonneg m n ⟨by linarith [ht.1],by linarith [ht.2,hB.2]⟩) (sq_nonneg _))
    · let t := (1+B)/2
      have ht : t ∈ Ioo 1 B := by unfold t; constructor <;> linarith
      refine ⟨t,Ioo_subset_Icc_self ht,mul_pos (second_pos m n (Ioo_subset_Icc_self ht)) ?_⟩
      exact mul_pos (tilt_pos m n ⟨by linarith [ht.1],by linarith [ht.2,hB.2]⟩ ht.2.ne)
        (sq_pos_of_pos (sub_pos.mpr ht.1))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hl.differentiable (by norm_num) x).hasDerivAt)
    (hdd.intervalIntegrable 1 B)
    ((hl.continuous_deriv (by norm_num)).intervalIntegrable 1 B)
  dsimp only [B] at he hp
  rw [he,lever_summit,lever_one,mul_zero,mul_zero,sub_self,zero_sub]
  exact neg_neg_of_pos hp

theorem cross_action {p q : Family}
    (hp : ∀ y, p.p (0,y) = bare m n 1 y) (hq : ∀ y, q.p (0,y) = bare m n (-1) y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ r : ℝ, p.action (summit m n) (0,r) - q.action (summit m n) (0,r) = c*r := by
  let f := fun t => deriv (background m n) t * deriv (lever m n) t
  let B := summit m n
  refine ⟨4*(∫ t in (1:ℝ)..B, f t),mul_ne_zero (by norm_num) (lever_action m n).ne,?_⟩
  intro r
  unfold Family.action
  rw [← intervalIntegral.integral_sub (f := fun t => p.v (0,(0,r)) t^2)
    (g := fun t => q.v (0,(0,r)) t^2)
    (((p.vc _).continuous.pow 2).intervalIntegrable ..)
    (((q.vc _).continuous.pow 2).intervalIntegrable ..)]
  have he (t : ℝ) : p.v (0,(0,r)) t^2 - q.v (0,(0,r)) t^2 = (4*r)*f t := by
    rw [profile_v hp,profile_v hq]
    dsimp only [f]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring
end Wells

end Thirteen.Classic.Tuning
