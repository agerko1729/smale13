module

public import Thirteen.Classic.Basic
public import Thirteen.Classic.Inverse
public import Thirteen.Pulse.Global
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

private theorem bounded_extension {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (T : ℝ) :
    ∃ (Q : ℝ → ℝ) (B : ℝ), ContDiff ℝ 1 Q ∧ (∀ x, |Q x| ≤ B) ∧ EqOn Q P (Icc 0 T) := by
  let Q := fun x => P x * Real.smoothTransition (x+1) * Real.smoothTransition (T+1-x)
  have hc : ContDiff ℝ 1 Q := by unfold Q; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (-1 : ℝ) (T+1))
    hc.continuous.abs.continuousOn
  refine ⟨Q,max B 0,hc,?_,?_⟩
  · intro x
    by_cases h : x ∈ Icc (-1 : ℝ) (T+1)
    · exact (hB ⟨x,h,rfl⟩).trans (le_max_left _ _)
    have he : Q x = 0 := by
      unfold Q
      rw [mem_Icc,not_and_or] at h
      rcases h with h|h
      · rw [Real.smoothTransition.zero_of_nonpos (show x+1 ≤ 0 by linarith),mul_zero,zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos (show T+1-x ≤ 0 by linarith),mul_zero]
    rw [he,abs_zero]
    exact le_max_right _ _
  · intro x hx
    unfold Q
    rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hx.2]),mul_one,mul_one]

private theorem inverse_arc {Q : ℝ → ℝ} {B R T μ : ℝ} (hQ : ContDiff ℝ 1 Q)
    (hB : ∀ x, |Q x| ≤ B) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧
      ∀ s ∈ Icc 0 R, HasDerivAt y ((s + Q (T - y s) - Q T) / μ) s := by
  obtain ⟨W,U,hW,hU,he⟩ := bounded_extension (P := id) contDiff_id R
  let v := fun s z => (W s + Q (T-z) - Q T) / μ
  have hs : ContDiff ℝ 1 (Function.uncurry v) := by unfold Function.uncurry v; fun_prop
  have hb (s z) : |v s z| ≤ (U+B+B)/μ := by
    unfold v
    rw [abs_div,abs_of_pos hμ]
    apply div_le_div_of_nonneg_right _ hμ.le
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hU s) (hB _))) (hB T))
  obtain ⟨y,h0,hy⟩ := Pulse.exists_arc hs hb hR 0
  exact ⟨y,h0,fun s hs' => by simpa only [v,he hs',id_eq] using hy s hs'⟩

/-- The loss of height is a regular coordinate on the entire branch.
The gap has derivative one at any zero, so it cannot return to zero. -/
private theorem increasing_arc {Q : ℝ → ℝ} {B T μ : ℝ} (hQ : ContDiff ℝ 1 Q)
    (hB : ∀ x, |Q x| ≤ B) (hT : 0 < T) (hμ : 0 < μ) :
    ∃ (R : ℝ) (y : ℝ → ℝ), 0 < R ∧ y 0 = 0 ∧ T < y R ∧
      ContinuousOn y (Icc 0 R) ∧ StrictMonoOn y (Icc 0 R) ∧
      ∀ s ∈ Ioo 0 R, 0 < s + Q (T-y s) - Q T ∧
        HasDerivAt y ((s + Q (T-y s) - Q T) / μ) s := by
  have hB' := (abs_nonneg _).trans (hB 0)
  let S := 2*B+μ
  let R := S+T+1
  have hS : 0 < S := by unfold S; positivity
  have hSR : S < R := by unfold R; linarith
  have hR : 0 < R := hS.trans hSR
  obtain ⟨y,h0,hy⟩ := inverse_arc (T := T) hQ hB hR.le hμ
  have hc : ContinuousOn y (Icc 0 R) := fun s hs => (hy s hs).continuousAt.continuousWithinAt
  let G := fun s => s + Q (T - y s) - Q T
  let G' := fun s => 1 + deriv Q (T-y s) * (0 - G s / μ)
  have hG (s) (hs : s ∈ Icc 0 R) : HasDerivAt G (G' s) s := by
    have h := (hQ.differentiable one_ne_zero (T-y s)).hasDerivAt
    exact ((hasDerivAt_id' s).fun_add (h.comp s
      ((hasDerivAt_const s T).fun_sub (hy s hs)))).sub_const (Q T)
  have hge : ∀ ⦃s⦄, s ∈ Icc 0 R → 0 ≤ G s := by
    apply image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun _ => 0) (f' := fun _ => 0) continuousOn_const
      (fun s _ => (hasDerivAt_const s 0).hasDerivWithinAt) (by simp [G,h0])
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    intro s hs he
    simp [G',← he]
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 R) : 0 < G s := by
    have hs' := Ioo_subset_Icc_self hs
    apply lt_of_le_of_ne (hge hs')
    intro h
    have hm : IsLocalMin G s := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact h ▸ hge hz
    have hh := hm.hasDerivAt_eq_zero (hG s hs')
    simp [G',← h] at hh
  have hm : StrictMonoOn y (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 R) hc
    rw [interior_Icc]
    intro s hs
    rw [(hy s (Ioo_subset_Icc_self hs)).deriv]
    exact div_pos (hpos s hs) hμ
  have hs : 0 ≤ y S := h0 ▸ hm.monotoneOn ⟨le_rfl,hR.le⟩ ⟨hS.le,hSR.le⟩ hS.le
  have hsub := Icc_subset_Icc_left (b := R) hS.le
  have hlast : MonotoneOn (fun z => y z - z) (Icc S R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ((hc.mono hsub).sub continuousOn_id)
      (f' := fun z => G z / μ - 1)
    · exact fun s hs => ((hy s (hsub (interior_subset hs))).fun_sub
        (hasDerivAt_id' s)).hasDerivWithinAt
    · intro s hs
      have h := (interior_subset hs).1
      change 2*B+μ ≤ s at h
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hμ).mpr
      unfold G
      linarith [(abs_le.mp (hB T)).2,(abs_le.mp (hB (T-y s))).1]
  have ht : T < y R := by
    have h := hlast ⟨le_rfl,hSR.le⟩ ⟨hSR.le,le_rfl⟩ hSR.le
    have hr : R = S+T+1 := rfl
    dsimp only at h
    linarith
  exact ⟨R,y,hR,h0,ht,hc,hm,fun s hs => ⟨hpos s hs,hy s (Ioo_subset_Icc_self hs)⟩⟩

theorem lower_exists_one (μ T : ℝ) (P : ℝ → ℝ) (hc : ContDiff ℝ 1 P)
    (hμ : 0 < μ) (hT : 0 < T) : ∃ L, Lower μ T P L := by
  obtain ⟨Q,B,hQ,hB,hQP⟩ := bounded_extension hc T
  obtain ⟨R,y,hR,h0,hy,hc,hm,hd⟩ := increasing_arc hQ hB hT hμ
  obtain ⟨g,hg⟩ := interval_inverse hR.le hc hm
  let L := fun s => P T - g (T-s)
  have hi {x : ℝ} (hx : x ∈ Ico 0 T) : T-x ∈ Ioo (y 0) (y R) := by
    rw [h0]
    exact ⟨sub_pos.mpr hx.2,(sub_le_self _ hx.1).trans_lt hy⟩
  have he {x : ℝ} (hx : x ∈ Ico 0 T) :
      g (T-x)+Q (T-y (g (T-x))) - Q T = P x-L x := by
    rw [hg.right _ (Ioo_subset_Icc_self (hi hx)),sub_sub_cancel,
      hQP (Ico_subset_Icc_self hx),hQP ⟨hT.le,le_rfl⟩]
    unfold L
    ring
  have hh {x : ℝ} (hx : x ∈ Ico 0 T) :
      0 < P x-L x ∧ HasDerivAt g (μ / (P x-L x)) (T-x) := by
    obtain ⟨h1,h2⟩ := hd _ (hg.interior hR.le (hi hx))
    rw [he hx] at h1 h2
    exact ⟨h1,by simpa only [inv_div] using (hg.deriv (hi hx) h2 (div_pos h1 hμ).ne')⟩
  refine ⟨L,?_,?_,fun x hx => sub_pos.mp (hh hx).1,?_⟩
  · apply ContinuousOn.sub continuousOn_const
    apply hg.cont.comp (continuousOn_const.sub continuousOn_id)
    intro s hs
    rw [h0]
    exact ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans hy.le⟩
  · have h := hg.left 0 ⟨le_rfl,hR.le⟩
    rw [h0] at h
    simp [L,h]
  · intro x hx
    have h := (hh ⟨hx.1.le,hx.2⟩).2
    refine ((hasDerivAt_const x (P T)).fun_sub (h.comp x
      ((hasDerivAt_const x T).fun_sub (hasDerivAt_id' x)))).congr_deriv ?_
    ring

theorem lower_exists (μ T : ℝ) (P : ℝ → ℝ) (hc : ContDiff ℝ 2 P)
    (hμ : 0 < μ) (hT : 0 < T) : ∃ L, Lower μ T P L :=
  lower_exists_one μ T P (hc.of_le (by norm_num)) hμ hT

theorem upper_exists (μ T : ℝ) (P : ℝ → ℝ) (hc : ContDiff ℝ 2 P)
    (hμ : 0 < μ) (hT : 0 < T) : ∃ U, Upper μ T P U := by
  obtain ⟨L,h⟩ := lower_exists μ T (fun x => -P x) hc.neg hμ hT
  refine ⟨fun x => -L x,h.cont.neg,by simp [h.peak],?_,?_⟩
  · intro x hx
    have := h.below x hx
    linarith
  · intro x hx
    refine (h.deriv x hx).fun_neg.congr_deriv ?_
    ring

end Thirteen.Classic
