module

public import Thirteen.Pulse.Kernel
public import Thirteen.Pulse.Speed

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology BigOperators

def step (n : ℕ) : ℝ := (1/2)^n * (1/2)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1/2 := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold step
  linarith

theorem step_limit : Tendsto step atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  unfold step
  simpa only [zero_mul] using h.mul_const (1/2)

def freq (L : ℕ) := Real.pi / L

theorem freq_pos {L : ℕ} (h : 0 < L) : 0 < freq L := by unfold freq; positivity

theorem freq_half {L : ℕ} (h : 0 < L) : freq L * L = Real.pi :=
  div_mul_cancel₀ _ (by exact_mod_cast h.ne')

/-- The normalization gives unit mass on an individual slot. The pulse
    width shrinks faster than the regularization scale. -/
def schedule (w : List Stage) (hw : 0 < w.length) (n : ℕ) : Forcing w.length where
  g j := w.get j
  phase j := freq w.length * ((j.val : ℝ)+1/2)
  coeff _ := (mass (freq w.length) ((step n)^2))⁻¹
  eps := step n
  lam := ((step n)^2)^2
  omega := freq w.length
  eps_pos := step_pos n
  lam_pos := pow_pos (pow_pos (step_pos n) _) _
  omega_pos := freq_pos hw

variable (w : List Stage) (hw : 0 < w.length)

theorem own (n : ℕ) (j : Fin w.length) (t : ℝ) :
    (schedule w hw n).pulse j (j.val+t) = rate (freq w.length) ((step n)^2) t := by
  have e : freq w.length * (j.val+t) - freq w.length * (j.val+1/2) =
      freq w.length * (t-1/2) := by ring
  simp only [schedule, Forcing.pulse, e, rate, raw]
  simp only [div_eq_mul_inv]
  ring

theorem off_sin {L : ℕ} (hL : 0 < L) {i j : Fin L} (he : i ≠ j)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Real.sin (freq L * (j.val+t) - freq L * (i.val+1/2)) ≠ 0 := by
  let d := (j.val:ℝ) + t - (i.val+1/2)
  rw [← mul_sub]
  change Real.sin (freq L * d) ≠ 0
  have a : (i.val:ℝ)+1 ≤ L := by exact_mod_cast i.isLt
  have b : (j.val:ℝ)+1 ≤ L := by exact_mod_cast j.isLt
  have p : -(L:ℝ) < d ∧ d < L := by
    unfold d
    constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) i.val,
      Nat.cast_nonneg (α := ℝ) j.val]
  have f := freq_pos hL
  have hm := freq_half hL
  rcases lt_or_gt_of_ne he with h | h
  · have c : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val < j.val from h)
    have hd : 0 < d := by unfold d; linarith [ht.1]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos f hd)
      ((mul_lt_mul_of_pos_left p.2 f).trans_eq hm)).ne'
  · have c : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val < i.val from h)
    have hd : d < 0 := by unfold d; linarith [ht.2]
    have H := Real.sin_pos_of_pos_of_lt_pi (mul_pos f (neg_pos.mpr hd))
      ((mul_lt_mul_of_pos_left (neg_lt.mp p.1) f).trans_eq hm)
    rw [mul_neg, Real.sin_neg] at H
    exact (neg_pos.mp H).ne

theorem off_bound (j i : Fin w.length) (he : i ≠ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n t, t ∈ Icc 0 1 → ∀ x,
      |(schedule w hw n).pulse i (j.val+t)*(schedule w hw n).regular i x| ≤ K*step n := by
  let ω := freq w.length
  let h := fun t : ℝ => Real.sin (ω*(j.val+t)-ω*(i.val+1/2))^2
  have hc : Continuous h := by unfold h; fun_prop
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  have hp : 0 < h v := sq_pos_of_ne_zero (off_sin hw he hv)
  refine ⟨(1+ω^2) / h v * size (w.get i), mul_nonneg (by positivity) (size_nonneg _), ?_⟩
  intro n t ht x
  let F := schedule w hw n
  have hs := step_pos n
  have ha : 0 < (step n)^2 := by positivity
  have hb : (step n)^2 ≤ 1/2 := by nlinarith [step_le n]
  have hm := mass_pos (ω := ω) ha
  have hden : h v ≤ ((step n)^2)^2+h t :=
    le_trans (hv' ht) (le_add_of_nonneg_left (sq_nonneg _))
  have pn : 0 ≤ F.pulse i (j.val+t) :=
    div_nonneg (inv_nonneg.mpr hm.le) (hp.le.trans hden)
  have pe : F.pulse i (j.val+t) ≤ ((step n)^2*(1+ω^2)) / h v := by
    apply div_le_div₀ (by positivity) (mass_inv_le ha hb) hp hden
  rw [abs_mul, abs_of_nonneg pn]
  calc
    _ ≤ (((step n)^2*(1+ω^2)) / h v) * (size (w.get i) / step n) :=
      mul_le_mul pe (regular_bound F _ _) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem leakage (j : Fin w.length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n t, t ∈ Icc 0 1 → ∀ x,
      |(schedule w hw n).speed (j.val+t) x -
        rate (freq w.length) ((step n)^2) t * (schedule w hw n).regular j x|
          ≤ K*step n := by
  classical
  have hh (i : Fin w.length) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n t, t ∈ Icc 0 1 → ∀ x, i ≠ j →
      |(schedule w hw n).pulse i (j.val+t)*(schedule w hw n).regular i x| ≤ K*step n := by
    by_cases he : i = j
    · exact ⟨0, le_rfl, fun _ _ _ _ h => (h he).elim⟩
    obtain ⟨K,hK,hk⟩ := off_bound w hw j i he
    exact ⟨K,hK,fun n t ht x _ => hk n t ht x⟩
  choose K hk hK using hh
  let s := Finset.univ.erase j
  refine ⟨∑ i ∈ s, K i, Finset.sum_nonneg (fun i _ => hk i), ?_⟩
  intro n t ht x
  rw [← own w hw n j t, Forcing.speed,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i hi => hK i n t ht x (Finset.mem_erase.mp hi).1))

end Thirteen.Pulse
