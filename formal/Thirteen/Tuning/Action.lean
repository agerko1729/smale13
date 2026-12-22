module

public import Thirteen.Tuning.Precision

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs}
  {b : ℝ} {f : Family} {m : ℕ} {x z : ℝ} {A : I → ℝ → ℝ}

theorem Path.at_one (h : Path l q y) (hf : Shape f y b) (m : ℕ) (s : ℝ) :
    Tendsto (fun i => f.lo m b (q i) s 1) l (𝓝 (f.p (0,y) 1)) := by
  have H := h.track_at hf m s (tendsto_const_nhds (x := (1:ℝ))) (by
    filter_upwards [(h.peak m b s).eventually_const_lt hf.left] with i hi
    exact ⟨zero_le_one,hi.le⟩)
  simpa using H

theorem Path.flat_action (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z)
    (ha : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => A i 1) l (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := h.bounded f.smooth_v.continuous
  have hp := ((h.at_one hf m z).sub (h.bottom_lim hf m z)).const_mul K
  simp only [sub_self,mul_zero] at hp
  refine squeeze_zero_norm' ?_ hp
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.left,ha,hb] with i hi hs hA hB
  have hST := peak_mono (m := m) (b := b) hi hx
  have hn := f.low hi (zero_lt_one.trans (hs.trans hST))
  have H := Moment.delta hn (mass_pos m hi) hA le_rfl zero_le_one hs.le hST.le
    (k := 0) (K := K) (by
      intro t ht
      rw [sub_zero]
      linarith [hB t ⟨ht.1.le,by linarith [ht.2]⟩])
  simpa [Real.norm_eq_abs,Moment.at_zero hA] using H

theorem Family.action_deriv (f : Family) (y : Knobs) (t : ℝ) :
    HasDerivAt (fun u => f.action u y) ((f.v (0,y) t)^2) t := by
  have hc := (f.vc (0,y)).continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

def mismatch (f : Family) (m : ℕ) (b z : ℝ) (q : Param) (y : Knobs) (A : ℝ → ℝ) (t : ℝ) :=
  A t + f.v q t * (f.p q t - f.lo m b q z t) - f.action t y

theorem mismatch_deriv {p : Param} {a : ℝ → ℝ} (ha : Adjoint f m b x z p a)
    (hp : 0 < p.1) (hx : x < z) {t : ℝ} (ht : t ∈ Ioo 0 (peak m b p x)) :
    HasDerivAt (mismatch f m b z p y a)
      (f.w p t*(f.p p t-f.lo m b p z t) + (f.v p t)^2-(f.v (0,y) t)^2) t := by
  have hst := peak_mono (b := b) (m := m) hp hx
  have hn := f.low hp ((ht.1.trans ht.2).trans hst)
  have d := (hn.deriv t ⟨ht.1,ht.2.trans hst⟩)
  refine (((Moment.deriv ha t ht).add ((f.vd p t).mul ((f.pd p t).sub d))).sub
    (f.action_deriv y t)).congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

theorem Path.mismatch (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z)
    (ha : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => Tuning.mismatch f m b z (q i) y (A i) (Tuning.peak m b (q i) x) -
      Tuning.mismatch f m b z (q i) y (A i) 1) l (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := h.bounded f.smooth_w
  have hk := zero_lt_one.trans hK
  have heq : Continuous (Function.uncurry fun p t => (f.v p t)^2) :=
    f.smooth_v.continuous.pow 2
  apply Metric.tendsto_nhds.mpr
  intro e he
  let d := e/(8*K)
  have hd : 0 < d := div_pos he (by positivity)
  have hd' : d*K = e/8 := by dsimp [d]; field_simp
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.left,
    (h.peak m b x).eventually_lt_const hf.right,ha,hb,h.track hf m z hd,
    h.close f.smooth.continuous hd,h.close heq (by positivity : 0 < e/4)]
    with i hi hs ht hA hB hN hP hV
  have hst := peak_mono (m := m) (b := b) hi hx
  have hn := f.low hi (zero_lt_one.trans (hs.trans hst))
  let S := Tuning.peak m b (q i) x
  let G := Tuning.mismatch f m b z (q i) y (A i)
  have hca : Continuous (fun t => f.action t y) :=
    continuous_iff_continuousAt.mpr (fun t => (f.action_deriv y t).continuousAt)
  have hc : ContinuousOn G (Icc 1 S) :=
    (((Moment.cont hA).mono (Icc_subset_Icc zero_le_one le_rfl)).add
      ((f.vc _).continuous.continuousOn.mul ((f.pc _).continuous.continuousOn.sub
        (hn.cont.mono (Icc_subset_Icc zero_le_one hst.le))))).sub hca.continuousOn
  have H := delta_const (k := e/2) hs.le hc (by
    intro t ht'
    have hu : t ∈ Icc 0 2 := ⟨(zero_lt_one.trans ht'.1).le,(ht'.2.trans ht).le⟩
    refine ⟨_,mismatch_deriv hA hi hx ⟨zero_lt_one.trans ht'.1,ht'.2⟩,?_⟩
    have hN' := hN t ⟨hu.1,ht'.2.le.trans hst.le⟩
    rw [max_eq_left ht'.1.le] at hN'
    have he' : |f.p (q i) t-f.lo m b (q i) z t| ≤ 2*d := by
      have hsum := abs_sub_le (f.p (q i) t) (f.p (0,y) t) (f.lo m b (q i) z t)
      rw [abs_sub_comm (f.p (0,y) t)] at hsum
      linarith [hP t hu]
    rw [add_sub_assoc]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    have hmul := mul_le_mul (le_trans (hB t hu) (sub_le_self K zero_le_one)) he'
      (abs_nonneg _) hk.le
    linarith [hV t hu])
  rw [Real.dist_eq,sub_zero]
  exact H.trans_lt (by nlinarith)

theorem Path.action (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z) :
    Tendsto (fun i => mass m (q i).1 * Real.log (f.separation m b x z (q i)))
      l (𝓝 (-f.action b y)) := by
  obtain ⟨A,hA⟩ := h.adjoint hf m hx
  have hp := (h.precision hf m hx hA).mul (rho_lim m h.zero)
  have hd := h.mismatch hf m hx hA
  have hm := h.flat_action hf m hx hA
  have hv₁ := h.eval f.smooth_v.continuous (tendsto_const_nhds (x := (1:ℝ)))
  have hr₁ := (h.eval f.smooth.continuous (tendsto_const_nhds (x := (1:ℝ)))).sub
    (h.at_one hf m z)
  have hv₂ := h.eval f.smooth_v.continuous (h.peak m b x)
  have hr₂ := (h.gap hf m hx).mul (rho_lim m h.zero)
  have hs := (f.action_deriv y b).continuousAt.tendsto.comp (h.peak m b x)
  have H := ((((hp.sub hd).sub hm).sub (hv₁.mul hr₁)).add (hv₂.mul hr₂)).sub hs
  simp only [sub_self,mul_zero,add_zero,zero_sub] at H
  refine H.congr' ?_
  filter_upwards [h.pos] with i hi
  have h1 : f.action 1 y = 0 := by simp [Family.action]
  have hr := (rho_pos m hi).ne'
  simp only [Tuning.mismatch,Function.comp_apply,mass,h1,div_mul_cancel₀ _ hr]
  field_simp
  ring

end Thirteen.Classic.Tuning
