module

public import Thirteen.Factory.Grid
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable (m n : ℕ)

theorem root_smooth : ContDiff ℝ 2 (rootProduct m n) := by
  exact contDiff_prod (fun _ _ => (contDiff_id.sub contDiff_const).pow _)

theorem smooth : ContDiff ℝ 2 (background m n) :=
  ((contDiff_id.sub contDiff_const).mul (root_smooth m n)).div_const _

theorem root_deriv {t : ℝ} (ht : 1/8 ≤ t) :
    HasDerivAt (rootProduct m n) (rootProduct m n t * slope m n t) t := by
  let p := power m
  let f := fun (i : Fin (n+1)) (t : ℝ) => (t-center i)^p
  have hd (i : Fin (n+1)) : HasDerivAt (f i) (f i t * (p / (t-center i))) t := by
    refine (((hasDerivAt_id' t).sub_const (center i)).pow p).congr_deriv ?_
    have he : (t-center i) ≠ 0 := (sub_pos.mpr ((center_bounds i).2.trans_le ht)).ne'
    have hp := power_pos m
    unfold f
    rw [show (t-center i)^p = (t-center i)^(p-1)*(t-center i) by rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ p from hp)]]
    field_simp
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i)).congr_deriv ?_
  rw [slope,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul,← mul_assoc,Finset.prod_erase_mul _ (fun j => f j t) hi]
  rfl

theorem slope_deriv {t : ℝ} (ht : 1/8 ≤ t) :
    ∃ d, d ≤ 0 ∧ HasDerivAt (slope m n) d t := by
  let k := fun (i : Fin (n+1)) => -(power m : ℝ)/(t-center i)^2
  refine ⟨∑ i, k i,Finset.sum_nonpos (fun i _ => div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)),?_⟩
  unfold slope
  apply HasDerivAt.fun_sum
  intro i _
  have he := (sub_pos.mpr ((center_bounds i).2.trans_le ht)).ne'
  refine ((hasDerivAt_const t (power m : ℝ)).fun_div
    ((hasDerivAt_id' t).sub_const (center i)) he).congr_deriv ?_
  unfold k
  ring

def signPart (t : ℝ) := 1 + (t-summit m n)*slope m n t

def rate (t : ℝ) := rootProduct m n t * signPart m n t / rootProduct m n (summit m n)

theorem bg_deriv {t : ℝ} (ht : 1/8 ≤ t) : HasDerivAt (background m n) (rate m n t) t := by
  refine ((((hasDerivAt_id' t).sub_const (summit m n)).fun_mul
    (root_deriv m n ht)).div_const _).congr_deriv ?_
  unfold rate signPart
  ring

theorem sign_zero : signPart m n 1 = 0 := by
  have h : 0 < slope m n 1 := slope_pos m n (by norm_num)
  unfold signPart summit
  field_simp
  ring

theorem sign_neg {t : ℝ} (ht : t ∈ Ico (1/8) 1) : signPart m n t < 0 := by
  have h := slope_anti m n ht.1 (by norm_num) ht.2.le
  have hi : 0 < slope m n 1 := slope_pos m n (by norm_num)
  have hn : t - summit m n < 0 := sub_neg.mpr (ht.2.trans (summit_bounds m n).1)
  have hh := mul_le_mul_of_nonpos_left h hn.le
  have hz := sign_zero m n
  unfold signPart at hz ⊢
  nlinarith only [hh,hz,mul_pos hi (sub_pos.mpr ht.2)]

theorem sign_pos {t : ℝ} (ht : 1 < t) : 0 < signPart m n t := by
  have h := slope_anti m n (by norm_num) (show 1/8 ≤ t by linarith) ht.le
  have hi : 0 < slope m n t := slope_pos m n (by linarith)
  have hn : 1 - summit m n < 0 := sub_neg.mpr (summit_bounds m n).1
  have hh := mul_le_mul_of_nonpos_left h hn.le
  have hz := sign_zero m n
  unfold signPart at hz ⊢
  nlinarith only [hh,hz,mul_pos hi (sub_pos.mpr ht)]

theorem rate_pos {t : ℝ} (ht : 1 < t) : 0 < rate m n t :=
  div_pos (mul_pos (root_pos m n (by linarith)) (sign_pos m n ht)) (root_summit m n)

theorem rate_zero : rate m n 1 = 0 := by simp [rate,sign_zero]

theorem rate_summit : rate m n (summit m n) = 1 := by
  simp [rate,signPart,(root_summit m n).ne']

theorem below {t : ℝ} (h : t ∈ Ico (1/8 : ℝ) (summit m n)) : background m n t < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h.2) (root_pos m n h.1))
    (root_summit m n)

theorem summit_zero : background m n (summit m n) = 0 := by simp [background]

theorem bg_anti : StrictAntiOn (background m n) (Icc (1/8) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (smooth m n).continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(bg_deriv m n ht.1.le).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (root_pos m n ht.1.le) (sign_neg m n ⟨ht.1.le,ht.2⟩))
    (root_summit m n)

theorem second_pos {t : ℝ} (ht : t ∈ Icc 1 (summit m n)) :
    0 < deriv (deriv (background m n)) t := by
  have h : (1/8:ℝ) < t := by linarith [ht.1]
  obtain ⟨e,he,hd⟩ := slope_deriv m n h.le
  let k := slope m n t + (t-summit m n)*e
  have hk : 0 < k := add_pos_of_pos_of_nonneg (slope_pos m n h.le)
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) he)
  have hsign : HasDerivAt (signPart m n) k t := by
    unfold signPart k
    simpa only [one_mul] using
      ((((hasDerivAt_id' t).sub_const (summit m n)).fun_mul hd).const_add 1)
  have hsign' : 0 ≤ signPart m n t := by
    rcases ht.1.eq_or_lt with rfl | h'
    · rw [sign_zero]
    exact (sign_pos m n h').le
  have h' := ((root_deriv m n h.le).fun_mul hsign).div_const (rootProduct m n (summit m n))
  have he' : deriv (background m n) =ᶠ[𝓝 t] rate m n := by
    filter_upwards [lt_mem_nhds h] with u hu
    exact (bg_deriv m n hu.le).deriv
  rw [(h'.congr_of_eventuallyEq he').deriv]
  have hs := slope_pos m n h.le
  have hr := root_pos m n h.le
  have hb := root_summit m n
  positivity

theorem low_product {t : ℝ} (ht : t ∈ Icc 0 (1/8)) :
    2*rootProduct m n t ≤ rootProduct m n (1/2) := by
  let f := fun (i : Fin (n+1)) x => (x-center i)^power m
  have hineq (i : Fin (n+1)) : 2*f i t ≤ f i (1/2) := by
    have h := center_bounds i
    have hd : |t-center i| ≤ 1/8 := abs_le.mpr ⟨by linarith [h.2,ht.1],by linarith [ht.2,h.1]⟩
    have h2 : (2:ℝ) ≤ 2^(power m) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ power m from power_pos m)
    calc
      _ ≤ 2^(power m) * |t-center i|^(power m) := by
        rw [← abs_pow,abs_of_nonneg ((power_even m).pow_nonneg _)]
        exact mul_le_mul_of_nonneg_right h2 ((power_even m).pow_nonneg _)
      _ = (2*|t-center i|)^power m := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [h.2]) _
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (n+1))))
    (fun i _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ((power_even m).pow_nonneg (t-center i)))
    (fun i _ => hineq i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin] at hprod
  have h2 : (2:ℝ) ≤ 2^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
  exact (mul_le_mul_of_nonneg_right h2 (root_nonneg m n t)).trans hprod

theorem minimum {t : ℝ} (ht : t ∈ Ico 0 1) : background m n 1 < background m n t := by
  by_cases h : 1/8 ≤ t
  · exact bg_anti m n ⟨h,ht.2.le⟩ (by norm_num) ht.2
  have hp := low_product m n ⟨ht.1,le_of_not_ge h⟩
  have hb := (summit_bounds m n).1
  have hhalf : background m n 1 < background m n (1/2) :=
    bg_anti m n (by norm_num) (by norm_num) (by norm_num)
  apply hhalf.trans_le
  unfold background
  apply div_le_div_of_nonneg_right _ (root_summit m n).le
  have h₁ := mul_le_mul_of_nonpos_left hp (show 1/2-summit m n ≤ 0 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 2*(1/2-summit m n) ≤ t-summit m n by linarith [ht.1])
    (root_nonneg m n t)
  linarith only [h₁,h₂]

end Wells

end Thirteen.Classic.Tuning
