module

public import Thirteen.Tuning.Factory

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

theorem delta_bound {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ |d| ≤ e) :
    |f b-f a| ≤ g b-g a := by
  have h₁ : g a-f a ≤ g b-f b := by
    apply rise (f := fun t => g t-f t) hab (hg.sub hf)
    intro t ht
    obtain ⟨d,e,hd,he,hde⟩ := h t ht
    exact ⟨_,he.sub hd, sub_nonneg.mpr ((le_abs_self d).trans hde)⟩
  have h₂ : g a+f a ≤ g b+f b := by
    apply rise (f := fun t => g t+f t) hab (hg.add hf)
    intro t ht
    obtain ⟨d,e,hd,he,hde⟩ := h t ht
    exact ⟨_,he.add hd,by linarith [(abs_le.mp hde).1]⟩
  rw [abs_le]
  constructor <;> linarith

theorem delta_const {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ |d| ≤ k) :
    |f b-f a| ≤ k*(b-a) := by
  rw [mul_sub]
  apply delta_bound (g := fun t => k*t) hab hf (continuousOn_const.mul continuousOn_id)
  intro t ht
  obtain ⟨d,hd,hk⟩ := h t ht
  exact ⟨d,k,hd,by simpa using (hasDerivAt_id t).const_mul k,hk⟩

theorem Moment.delta {μ S T K k : ℝ} {P V N A : ℝ → ℝ}
    (hl : Lower μ T P N) (hμ : 0 < μ) (ha : Moment μ S P V N A)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ S) (hST : S ≤ T)
    (h : ∀ t ∈ Ioo u v, |V t-k| ≤ K) :
    |A v-A u-k*(N v-N u)| ≤ K*(N v-N u) := by
  have hn := hl.cont.mono (Icc_subset_Icc hu (hv.trans hST))
  have hc : ContinuousOn (fun t => A t-k*N t) (Icc u v) :=
    (ha.cont.mono (Icc_subset_Icc hu hv)).sub (continuousOn_const.mul hn)
  have he := delta_bound (g := fun t => K*N t) huv hc (continuousOn_const.mul hn) (by
    intro t ht
    have hz : t ∈ Ioo 0 S := ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩
    have hp := hl.deriv t ⟨hz.1,hz.2.trans_le hST⟩
    have hr : 0 < μ/(P t-N t) := div_pos hμ (sub_pos.mpr (hl.below t ⟨hz.1.le,hz.2.trans_le hST⟩))
    refine ⟨_,_,(ha.deriv t hz).sub (hp.const_mul k),hp.const_mul K,?_⟩
    rw [←sub_mul,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right (h t ht) hr.le)
  convert he using 1 <;> ring_nf

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs} {b : ℝ} {f : Family}

theorem Path.track (h : Path l q y) (hf : Shape f y b) (m : ℕ) (s : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ t ∈ Icc 0 (Tuning.peak m b (q i) s),
      |f.lo m b (q i) s t-f.p (0,y) (max t 1)| < e := by
  have he' : 0 < e/4 := by positivity
  filter_upwards [h.pos,(h.peak m b s).eventually_const_lt hf.left,
    (h.peak m b s).eventually_lt_const hf.right, h.close f.smooth.continuous he',
    (mass_lim m h.zero).eventually_lt_const (mul_pos he' he')] with i hi ha hd hc hμ t ht
  let T := Tuning.peak m b (q i) s
  have hp := mass_pos m hi
  have hn := f.low hi (lt_trans zero_lt_one ha)
  have hui : max t 1 ∈ Icc t T := ⟨le_max_left _ _,max_le ht.2 ha.le⟩
  have hu := hn.upperBound hp ht.1 hui
  have hm (z : ℝ) (hz : z ∈ Icc t T) : f.p (0,y) (max t 1)-e/4 ≤ f.p (q i) z := by
    have hz' := abs_lt.mp (hc z ⟨ht.1.trans hz.1,hz.2.trans hd.le⟩)
    have hv : f.p (0,y) (max t 1) ≤ f.p (0,y) z := by
      rcases le_total z 1 with h₁ | h₁
      · rw [max_eq_right (hz.1.trans h₁)]
        exact hf.min z ⟨ht.1.trans hz.1,h₁⟩
      · exact hf.mono ⟨le_max_right _ _,hui.2.trans hd.le⟩ ⟨h₁,hz.2.trans hd.le⟩ (max_le hz.1 h₁)
    linarith
  have hh := hn.minBound hp he' ht hm
  have hhi := abs_lt.mp (hc (max t 1) ⟨ht.1.trans hui.1,hui.2.trans hd.le⟩)
  have hk := (div_lt_iff₀ he').mpr hμ
  have hmul : mass m (q i).1/(e/4)*(Tuning.peak m b (q i) s-t) < e/2 := by
    nlinarith [ht.1, div_pos hp he']
  rw [abs_lt]
  constructor <;> linarith

theorem Path.track_at (h : Path l q y) (hf : Shape f y b) (m : ℕ) (s : ℝ)
    {u : I → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a))
    (hi : ∀ᶠ i in l, u i ∈ Icc 0 (Tuning.peak m b (q i) s)) :
    Tendsto (fun i => f.lo m b (q i) s (u i)) l (𝓝 (f.p (0,y) (max a 1))) := by
  have hf' := ((f.pc (0,y)).continuous.tendsto _).comp (hu.max (tendsto_const_nhds (x := (1:ℝ))))
  have hh : Tendsto (fun i => f.lo m b (q i) s (u i)-f.p (0,y) (max (u i) 1)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hi,h.track hf m s he] with i hi' hg
    simpa [Real.dist_eq] using hg (u i) hi'
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh.add hf'

theorem Path.bottom_lim (h : Path l q y) (hf : Shape f y b) (m : ℕ) (s : ℝ) :
    Tendsto (fun i => f.lo m b (q i) s 0) l (𝓝 (f.p (0,y) 1)) := by
  have H := h.track_at hf m s (tendsto_const_nhds (x := (0:ℝ))) (by
    filter_upwards [(h.peak m b s).eventually_const_lt hf.left] with i hi
    exact ⟨le_rfl,(zero_lt_one.trans hi).le⟩)
  simpa using H

end Thirteen.Classic.Tuning
