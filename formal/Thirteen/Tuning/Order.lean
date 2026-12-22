module

public import Thirteen.Tuning.Stage
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology

namespace Tuning

theorem rise {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,h,_⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,h,h'⟩ := hd t ht
      rwa [h.deriv]
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- An inward comparison with no regularity required at either endpoint. -/
theorem fence {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, 0 < f t → ∃ d, HasDerivAt f d t ∧ 0 ≤ d)
    (hb : f b ≤ 0) : f a ≤ 0 := by
  by_contra! ha
  let A := Icc a b ∩ f ⁻¹' Iic 0
  have hA : IsCompact A := by
    exact isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨c,hc',hcmin⟩ := hA.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hb⟩
  obtain ⟨⟨hac,hcb⟩,hz⟩ := hc'
  have h : f a ≤ f c := by
    apply rise hac (hc.mono (Icc_subset_Icc le_rfl hcb))
    intro t ht
    apply hd t ⟨ht.1,ht.2.trans_le hcb⟩
    by_contra! hneg
    exact (not_le_of_gt ht.2) (hcmin ⟨⟨ht.1.le,ht.2.le.trans hcb⟩,hneg⟩)
  exact (not_le_of_gt ha) (h.trans hz)

end Tuning
open Tuning

variable {μ S T a b : ℝ} {P Q L N : ℝ → ℝ}

theorem Lower.mono (hl : Lower μ T P L) (hp : 0 < μ) : StrictMonoOn L (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hl.cont
  rw [interior_Icc]
  intro t ht
  rw [(hl.deriv t ht).deriv]
  exact div_pos hp (sub_pos.mpr (hl.below t ⟨ht.1.le,ht.2⟩))

theorem Lower.order (hl : Lower μ S P L) (hn : Lower μ T Q N) (hp : 0 < μ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : b ≤ S) (ht : b ≤ T)
    (hpq : ∀ t ∈ Ioo a b, P t ≤ Q t) (he : L b ≤ N b) : L a ≤ N a := by
  have hc := (hl.cont.mono (Icc_subset_Icc ha hs)).sub (hn.cont.mono (Icc_subset_Icc ha ht))
  refine sub_nonpos.mp (fence (f := fun t => L t-N t) hab hc ?_ (sub_nonpos.mpr he))
  intro t h hpos
  have h₁ : t ∈ Ioo 0 S := ⟨ha.trans_lt h.1,h.2.trans_le hs⟩
  have h₂ : t ∈ Ioo 0 T := ⟨ha.trans_lt h.1,h.2.trans_le ht⟩
  refine ⟨_,(hl.deriv t h₁).sub (hn.deriv t h₂),sub_nonneg.mpr ?_⟩
  have hlow := hl.below t ⟨h₁.1.le,h₁.2⟩
  have hpos' : N t < L t := sub_pos.mp hpos
  exact div_le_div_of_nonneg_left hp.le (sub_pos.mpr hlow) (by linarith [hpq t h])

theorem Lower.shift (hl : Lower μ T P L) (c : ℝ) :
    Lower μ T (fun t => P t + c) (fun t => L t + c) := by
  refine ⟨hl.cont.add continuousOn_const,congrArg (· + c) hl.peak,?_,?_⟩
  · exact fun t ht => add_lt_add_left (hl.below t ht) c
  · intro t ht
    convert (hl.deriv t ht).add_const c using 1
    rw [add_sub_add_right_eq_sub]

end Thirteen.Classic
