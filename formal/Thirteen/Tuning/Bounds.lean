module

public import Thirteen.Tuning.Order

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Tuning

variable {μ T a b : ℝ} {P L : ℝ → ℝ}

theorem Lower.minBound (hl : Lower μ T P L) (hp : 0 < μ)
    {m e : ℝ} (he : 0 < e) (ha : a ∈ Icc 0 T)
    (hm : ∀ t ∈ Icc a T, m ≤ P t) :
    m-e-μ/e*(T-a) ≤ L a := by
  let G := fun t => m-e-μ/e*(T-t)-L t
  have hc : ContinuousOn G (Icc a T) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).sub (hl.cont.mono (Icc_subset_Icc ha.1 le_rfl))
  have hT : G T ≤ 0 := by
    simp only [G, hl.peak, sub_self, mul_zero, sub_zero]
    linarith [hm T ⟨ha.2,le_rfl⟩]
  refine sub_nonpos.mp (fence (f := G) ha.2 hc ?_ hT)
  intro t h hg
  have he' : e ≤ P t-L t := by
    change 0 < m-e-μ/e*(T-t)-L t at hg
    linarith [hm t ⟨h.1.le,h.2.le⟩, mul_pos (div_pos hp he) (sub_pos.mpr h.2)]
  have hd := ((((hasDerivAt_id t).const_sub T).const_mul (μ/e)).const_sub (m-e)).sub
    (hl.deriv t ⟨ha.1.trans_lt h.1,h.2⟩)
  refine ⟨_,hd,?_⟩
  linarith [div_le_div_of_nonneg_left hp.le he he']

theorem Lower.upperBound (hl : Lower μ T P L) (hp : 0 < μ) (ha : 0 ≤ a)
    (hb : b ∈ Icc a T) : L a ≤ P b := by
  have h := (hl.mono hp).monotoneOn ⟨ha,hb.1.trans hb.2⟩ ⟨ha.trans hb.1,hb.2⟩ hb.1
  rcases eq_or_lt_of_le hb.2 with rfl | hb'
  · rwa [hl.peak] at h
  · exact h.trans (hl.below b ⟨ha.trans hb.1,hb'⟩).le

/-- Bounds for distances from the profile on a regular increasing leg. -/
theorem Lower.dist_le (hl : Lower μ T P L) (hp : 0 < μ)
    (hc : ContinuousOn P (Icc 0 T)) {l : ℝ} (hh : 0 < l)
    (ha : a ∈ Icc 0 T)
    (hd : ∀ t ∈ Ioo a T, ∃ d, HasDerivAt P d t ∧ l ≤ d) :
    P a-L a ≤ μ/l := by
  let G := fun t => P t-L t-μ/l
  have hG : ContinuousOn G (Icc a T) :=
    ((hc.sub hl.cont).mono (Icc_subset_Icc ha.1 le_rfl)).sub continuousOn_const
  have hT : G T ≤ 0 := by simp [G,hl.peak,(div_pos hp hh).le]
  refine sub_nonpos.mp (fence (f := G) ha.2 hG ?_ hT)
  intro t h hg
  obtain ⟨d,hP,hp'⟩ := hd t h
  have hv : μ/l ≤ P t-L t := (sub_pos.mp hg).le
  have hd' := (hP.sub (hl.deriv t ⟨ha.1.trans_lt h.1,h.2⟩)).sub_const (μ/l)
  refine ⟨_,hd',?_⟩
  have hq : μ/(P t-L t) ≤ l := (div_le_iff₀ ((div_pos hp hh).trans_le hv)).mpr
    (by simpa [mul_comm] using (div_le_iff₀ hh).mp hv)
  linarith

theorem Lower.dist_ge (hl : Lower μ T P L) (hp : 0 < μ)
    (hc : ContinuousOn P (Icc 0 T)) {K : ℝ} (hk : 0 < K)
    (ha : 0 ≤ a) (hgap : a + μ/K ≤ T)
    (hd : ∀ t ∈ Ioo a T, ∃ d, HasDerivAt P d t ∧ d ≤ K-1) :
    μ/K ≤ P a-L a := by
  have haT : a ≤ T := by linarith [div_pos hp hk]
  let G := fun t => μ/K - (P t-L t)-(t-a)
  have hG : ContinuousOn G (Icc a T) :=
    (continuousOn_const.sub ((hc.sub hl.cont).mono (Icc_subset_Icc ha le_rfl))).sub
      (continuousOn_id.sub continuousOn_const)
  have hT : G T ≤ 0 := by simp only [G,hl.peak]; linarith
  have h := fence (f := G) haT hG (by
    intro t h hg
    obtain ⟨d,hP,hp'⟩ := hd t h
    have hv : P t-L t ≤ μ/K := by
      change 0 < μ/K-(P t-L t)-(t-a) at hg
      linarith [h.1]
    have hd' := ((hP.sub (hl.deriv t ⟨ha.trans_lt h.1,h.2⟩)).const_sub (μ/K)).sub
      ((hasDerivAt_id t).sub_const a)
    refine ⟨_,hd',?_⟩
    have hq : K ≤ μ/(P t-L t) :=
      (le_div_iff₀ (sub_pos.mpr (hl.below t ⟨ha.trans h.1.le,h.2⟩))).mpr
        (by simpa [mul_comm] using (le_div_iff₀ hk).mp hv)
    linarith) hT
  simpa only [G,sub_self,sub_zero,sub_nonpos] using h

end Thirteen.Classic
