module

public import Thirteen.Tuning.Strict
public import Thirteen.Tuning.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

theorem primitive {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b)) :
    ∃ G : ℝ → ℝ, G a = 0 ∧ Continuous G ∧ ∀ t ∈ Icc a b, HasDerivAt G (g t) t := by
  let f := fun t : ℝ => g (max a (min b t))
  have hf : Continuous f := hc.comp_continuous (continuous_const.max (continuous_const.min
    continuous_id)) (fun t => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)
  let F := fun t : ℝ => ∫ u in a..t, f u
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact ⟨F,by simp [F],continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt),
    fun t ht => by simpa [f,min_eq_right ht.2,max_eq_right ht.1] using hd t⟩

/-- Partial action measured on the single longer excursion. -/
structure Moment (μ S : ℝ) (P V N A : ℝ → ℝ) : Prop where
  cont : ContinuousOn A (Icc 0 S)
  at_zero : A 0 = 0
  deriv : ∀ t ∈ Ioo 0 S, HasDerivAt A (V t * (μ/(P t-N t))) t

variable {μ S T K : ℝ} {P V L N A : ℝ → ℝ}

theorem Moment.mono (ha : Moment μ T P V N A) (h : S ≤ T) : Moment μ S P V N A :=
  ⟨ha.cont.mono (Icc_subset_Icc le_rfl h),ha.at_zero,
    fun t ht => ha.deriv t ⟨ht.1,ht.2.trans_le h⟩⟩

theorem moment_exists (hn : Lower μ T P N) (hs : 0 ≤ S) (h : S < T)
    (hc : ContinuousOn P (Icc 0 S)) (hv : ContinuousOn V (Icc 0 S)) :
    ∃ A, Moment μ S P V N A := by
  have hd : ContinuousOn (fun t => V t * (μ/(P t-N t))) (Icc 0 S) :=
    hv.mul (continuousOn_const.div (hc.sub (hn.cont.mono (Icc_subset_Icc le_rfl h.le)))
      (fun t ht => (sub_pos.mpr (hn.below t ⟨ht.1,ht.2.trans_lt h⟩)).ne'))
  obtain ⟨A,ha,hca,hda⟩ := primitive hs hd
  exact ⟨A,hca.continuousOn,ha,fun t ht => hda t ⟨ht.1.le,ht.2.le⟩⟩

/-- The logarithm of a finite lower chord, up to a controlled error.
No differentiability in the peak parameter is used. -/
theorem chord (hμ : 0 < μ) (hS : 0 ≤ S) (hST : S < T) (hc : ContinuousOn P (Icc 0 T))
    (hv : ∀ t ∈ Ioo 0 S, HasDerivAt P (V t) t)
    (hl : Lower μ S P L) (hn : Lower μ T P N) (ha : Moment μ S P V N A)
    (hK : 0 ≤ K) (hb : ∀ t ∈ Icc 0 S, μ ≤ K*(P t-N t)) :
    |μ * Real.log (L 0-N 0) + μ * Real.log (P 0-N 0) + A S -
      2*μ * Real.log (P S-N S)| ≤ K*(P S-N S) := by
  let D := fun t => L t-N t
  let R := fun t => P t-N t
  have hD (t : ℝ) (ht : t ∈ Icc 0 S) : 0 < D t :=
    sub_pos.mpr (hl.peaks hn hμ hc hST ht)
  have hR (t : ℝ) (ht : t ∈ Icc 0 S) : 0 < R t :=
    sub_pos.mpr (hn.below t ⟨ht.1,ht.2.trans_lt hST⟩)
  let G := fun t => μ *(Real.log (D t)+Real.log (R t))-A t
  have hD' : ContinuousOn D (Icc 0 S) := hl.cont.sub (hn.cont.mono (Icc_subset_Icc le_rfl hST.le))
  have hR' : ContinuousOn R (Icc 0 S) := (hc.sub hn.cont).mono (Icc_subset_Icc le_rfl hST.le)
  have hG : ContinuousOn G (Icc 0 S) :=
    (continuousOn_const.mul ((hD'.log (fun t ht => (hD t ht).ne')).add
      (hR'.log (fun t ht => (hR t ht).ne')))).sub ha.cont
  have hd (t : ℝ) (ht : t ∈ Ioo 0 S) : ∃ d : ℝ, HasDerivAt D d t ∧
      HasDerivAt G (μ/(R t)*d) t ∧ 0 ≤ d := by
    have ht' : t ∈ Icc 0 S := ⟨ht.1.le,ht.2.le⟩
    have hd₁ := hn.deriv t ⟨ht.1,ht.2.trans hST⟩
    let d := μ/(P t-L t)-μ/(P t-N t)
    have dD : HasDerivAt D d t := (hl.deriv t ht).sub hd₁
    have dR : HasDerivAt R (V t-μ/(P t-N t)) t := (hv t ht).sub hd₁
    have hd₂ := (((dD.log (hD t ht').ne').add (dR.log (hR t ht').ne')).const_mul μ).sub
      (ha.deriv t ht)
    have h₁ := (sub_pos.mpr (hl.below t ⟨ht.1.le,ht.2⟩))
    have h₂ : 0 < P t-N t := hR t ht'
    have h₃ : 0 < L t-N t := hD t ht'
    refine ⟨d,dD,hd₂.congr_deriv ?_,sub_nonneg.mpr ?_⟩
    · unfold D R d
      field_simp
      ring
    · exact div_le_div_of_nonneg_left hμ.le h₁ (by linarith)
  have H₁ : G 0 ≤ G S := by
    apply rise hS hG
    intro t ht
    obtain ⟨d,_,dg,hd'⟩ := hd t ht
    exact ⟨_,dg,mul_nonneg (div_pos hμ (hR t ⟨ht.1.le,ht.2.le⟩)).le hd'⟩
  have H₂ : K*D 0-G 0 ≤ K*D S-G S := by
    apply rise (f := fun t => K*D t-G t) hS ((continuousOn_const.mul hD').sub hG)
    intro t ht
    obtain ⟨d,dd,dg,hd'⟩ := hd t ht
    have hh : μ/(R t) ≤ K := (div_le_iff₀ (hR t ⟨ht.1.le,ht.2.le⟩)).mpr (hb _ ⟨ht.1.le,ht.2.le⟩)
    exact ⟨_,(dd.const_mul K).sub dg,sub_nonneg.mpr (mul_le_mul_of_nonneg_right hh hd')⟩
  have hk₁ := mul_nonneg hK (hD 0 ⟨le_rfl,hS⟩).le
  have hk₂ := mul_nonneg hK (hR S ⟨hS,le_rfl⟩).le
  simp only [D,R,G,ha.at_zero,hl.peak] at H₁ H₂ hk₁ hk₂
  rw [abs_le]
  constructor <;> linarith

end Thirteen.Classic.Tuning
