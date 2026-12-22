module

public import Thirteen.Tuning.Precision

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs}
  {b : ℝ} {f : Family} {m : ℕ} {a x z : ℝ}

theorem Path.local_mean (h : Path l q y) (hf : Shape f y b) {u v : I → ℝ}
    (hu : Tendsto u l (𝓝 b)) (hv : Tendsto v l (𝓝 b))
    {F G : I → ℝ → ℝ} {d : ℝ}
    (hd : ∀ᶠ i in l, ∃ t ∈ Icc (u i) (v i),
      F i (v i)-F i (u i) = f.v (q i) t * (G i (v i)-G i (u i)))
    (hg : Tendsto (fun i => (G i (v i)-G i (u i))/rho m (q i).1) l (𝓝 d)) :
    Tendsto (fun i => (F i (v i)-F i (u i))/rho m (q i).1) l (𝓝 d) := by
  let t := fun i => Classical.epsilon (fun r => r ∈ Icc (u i) (v i) ∧
    F i (v i)-F i (u i) = f.v (q i) r * (G i (v i)-G i (u i)))
  have ht : ∀ᶠ i in l, t i ∈ Icc (u i) (v i) ∧
      F i (v i)-F i (u i) = f.v (q i) (t i) * (G i (v i)-G i (u i)) :=
    hd.mono (fun _ hh => Classical.epsilon_spec hh)
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hv
    (ht.mono (fun _ hh => hh.1.1)) (ht.mono (fun _ hh => hh.1.2))
  have H := (h.eval f.smooth_v.continuous hl).mul hg
  rw [hf.slope,one_mul] at H
  exact H.congr' (ht.mono (fun i hi => by simp only [hi.2,mul_div_assoc]))

theorem Path.profile_delta (h : Path l q y) (hf : Shape f y b) (m : ℕ) (ha : a < x) :
    Tendsto (fun i => (f.p (q i) (Tuning.peak m b (q i) x) -
      f.p (q i) (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  apply h.local_mean hf (h.peak m b a) (h.peak m b x) (G := fun _ t => t)
  · filter_upwards [h.pos] with i hi
    have hst := peak_mono (m := m) (b := b) hi ha
    obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (f.p (q i)) (f.v (q i)) hst
      (f.pc _).continuous.continuousOn (fun t _ => f.pd _ t) id (fun _ => 1)
      continuousOn_id (fun t _ => hasDerivAt_id t)
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,by simpa only [id_eq,mul_one,one_mul,mul_comm] using he.symm⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.pos] with i hi
    unfold Tuning.peak
    have hr := (rho_pos m hi).ne'
    field_simp
    ring

theorem Path.lower_delta (h : Path l q y) (hf : Shape f y b) (m : ℕ)
    (ha : a < x) (hx : x < z) :
    Tendsto (fun i => (f.lo m b (q i) z (Tuning.peak m b (q i) x) -
      f.lo m b (q i) z (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  have H := ((h.profile_delta hf m ha).sub (h.gap hf m hx)).add (h.gap hf m (ha.trans hx))
  rw [sub_zero,add_zero] at H
  exact H.congr (fun _ => by ring)

theorem Path.moment_delta (h : Path l q y) (hf : Shape f y b) (m : ℕ)
    (ha : a < x) (hx : x < z)
    {A : I → ℝ → ℝ} (hA : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => (A i (Tuning.peak m b (q i) x) -
      A i (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  refine h.local_mean hf (h.peak m b a) (h.peak m b x) ?_ (h.lower_delta hf m ha hx)
  filter_upwards [h.pos,(h.peak m b a).eventually_const_lt (zero_lt_one.trans hf.left),hA]
    with i hi hs hA'
  have hu := peak_mono (m := m) (b := b) hi ha
  have hv := peak_mono (m := m) (b := b) hi hx
  have hn := f.low hi ((hs.trans hu).trans hv)
  let v := fun t => mass m (q i).1 / (f.p (q i) t-f.lo m b (q i) z t)
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (A i) (fun t => f.v (q i) t * v t)
    hu ((Moment.cont hA').mono (Icc_subset_Icc hs.le le_rfl))
    (fun t ht => Moment.deriv hA' t ⟨hs.trans ht.1,ht.2⟩) (f.lo m b (q i) z) v
    (hn.cont.mono (Icc_subset_Icc hs.le hv.le)) (fun t ht => hn.deriv t ⟨hs.trans ht.1,ht.2.trans hv⟩)
  have hpos : 0 < v t := div_pos (mass_pos m hi) (sub_pos.mpr (hn.below t
    ⟨(hs.trans ht.1).le,ht.2.trans hv⟩))
  refine ⟨t,⟨ht.1.le,ht.2.le⟩,mul_right_cancel₀ hpos.ne' ?_⟩
  linarith

theorem Path.ratio (h : Path l q y) (hf : Shape f y b) (m : ℕ)
    (ha : a < x) (hx : x < z) :
    Tendsto (fun i => slow m (q i).1 * (Real.log (f.separation m b x z (q i)) -
      Real.log (f.separation m b a z (q i)))) l (𝓝 (a-x)) := by
  obtain ⟨A,hA⟩ := h.adjoint hf m hx
  have hB : ∀ᶠ i in l, Adjoint f m b a z (q i) (A i) := by
    filter_upwards [h.pos,hA] with i hi hA'
    exact Moment.mono hA' (peak_mono hi ha).le
  have H := ((h.precision hf m hx hA).sub (h.precision hf m (ha.trans hx) hB)).sub
    (h.moment_delta hf m ha hx hA)
  rw [sub_self,zero_sub,neg_sub] at H
  exact H.congr (fun _ => by ring)

end Thirteen.Classic.Tuning
