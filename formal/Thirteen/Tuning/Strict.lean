module

public import Thirteen.Tuning.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Tuning

variable {μ S T a b : ℝ} {P Q L N : ℝ → ℝ}

theorem Lower.strictOrder (hl : Lower μ S P L) (hn : Lower μ T Q N) (hp : 0 < μ)
    (hcP : ContinuousOn P (Icc 0 S)) (hcQ : ContinuousOn Q (Icc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : b ≤ S) (ht : b ≤ T)
    (hpq : ∀ t ∈ Ioo a b, P t ≤ Q t) (he : L b < N b) : L a < N a := by
  have horder (t : ℝ) (h : t ∈ Icc a b) : L t ≤ N t :=
    hl.order hn hp (ha.trans h.1) h.2 hs ht
      (fun x hx => hpq x ⟨h.1.trans_lt hx.1,hx.2⟩) he.le
  by_contra! h
  have hh := le_antisymm (horder a ⟨le_rfl,hab⟩) h
  let f := fun t => N t - L t
  have hpN : 0 < f b := sub_pos.mpr he
  have hcN : ContinuousOn f (Icc a b) :=
    (hn.cont.mono (Icc_subset_Icc ha ht)).sub (hl.cont.mono (Icc_subset_Icc ha hs))
  have haN : f a = 0 := sub_eq_zero.mpr hh.symm
  obtain ⟨c,hc,hec⟩ := intermediate_value_Ioo hab hcN
    (show f b / 2 ∈ Ioo (f a) (f b) by constructor <;> linarith)
  let k := fun t => μ / ((P t-L t)*(Q t-N t))
  have hr (t : ℝ) (hx : t ∈ Icc a c) : 0 < P t - L t ∧ 0 < Q t - N t :=
    ⟨sub_pos.mpr (hl.below t ⟨ha.trans hx.1,hx.2.trans_lt (hc.2.trans_le hs)⟩),
      sub_pos.mpr (hn.below t ⟨ha.trans hx.1,hx.2.trans_lt (hc.2.trans_le ht)⟩)⟩
  have hk : ContinuousOn k (Icc a c) := by
    apply continuousOn_const.div
      (((hcP.sub hl.cont).mono (Icc_subset_Icc ha (hc.2.le.trans hs))).mul
        ((hcQ.sub hn.cont).mono (Icc_subset_Icc ha (hc.2.le.trans ht))))
    exact fun t h => (mul_pos (hr t h).1 (hr t h).2).ne'
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hk
  let g := fun t => -(Real.exp (-K*t) * f t)
  have hg : g a ≤ g c := by
    apply rise hc.1.le ((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id)).mul
      (hcN.mono (Icc_subset_Icc le_rfl hc.2.le))).neg
    intro t hd
    have hd' : t ∈ Icc a c := ⟨hd.1.le,hd.2.le⟩
    obtain ⟨hP,hQ⟩ := hr t hd'
    have hh' := hpq t ⟨hd.1,hd.2.trans hc.2⟩
    have hv : 0 ≤ f t := sub_nonneg.mpr (horder t ⟨hd.1.le,hd.2.le.trans hc.2.le⟩)
    have d : HasDerivAt f (μ/(Q t-N t)-μ/(P t-L t)) t :=
      (hn.deriv t ⟨ha.trans_lt hd.1,(hd.2.trans hc.2).trans_le ht⟩).sub
        (hl.deriv t ⟨ha.trans_lt hd.1,(hd.2.trans hc.2).trans_le hs⟩)
    have hle : μ/(Q t-N t)-μ/(P t-L t) ≤ K*f t := calc
      _ = k t * (f t + (P t-Q t)) := by unfold k f; field_simp; ring
      _ ≤ k t * f t := mul_le_mul_of_nonneg_left (by linarith) (by unfold k; positivity)
      _ ≤ K*f t := mul_le_mul_of_nonneg_right (hK ⟨t,hd',rfl⟩) hv
    have dq : HasDerivAt (fun u => Real.exp (-K*u)) (Real.exp (-K*t)*(-K)) t := by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id t).const_mul (-K)).exp
    refine ⟨_,(dq.mul d).neg,?_⟩
    nlinarith only [mul_nonneg (Real.exp_pos (-K*t)).le (sub_nonneg.mpr hle)]
  have gc : g c < 0 := by
    have : 0 < f c := by linarith
    exact neg_neg_of_pos (mul_pos (Real.exp_pos _) this)
  have ga : g a = 0 := by simp [g,haN]
  linarith

theorem Lower.peaks (hl : Lower μ S P L) (hn : Lower μ T P N) (hp : 0 < μ)
    (hc : ContinuousOn P (Icc 0 T)) (hST : S < T) {t : ℝ} (ht : t ∈ Icc 0 S) :
    N t < L t := by
  apply hn.strictOrder hl hp hc (hc.mono (Icc_subset_Icc le_rfl hST.le)) ht.1 ht.2
    hST.le le_rfl (fun _ _ => le_rfl)
  rw [hl.peak]
  exact hn.below S ⟨ht.1.trans ht.2,hST⟩

end Thirteen.Classic
