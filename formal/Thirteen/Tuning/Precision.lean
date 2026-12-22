module

public import Thirteen.Tuning.Tracking

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs}
  {b : ℝ} {f : Family} {m : ℕ} {x z : ℝ}

def Adjoint (f : Family) (m : ℕ) (b x z : ℝ) (q : Param) (A : ℝ → ℝ) : Prop :=
  Moment (mass m q.1) (Tuning.peak m b q x) (f.p q) (f.v q) (f.lo m b q z) A

theorem Path.adjoint (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z) :
    ∃ A : I → ℝ → ℝ, ∀ᶠ i in l, Adjoint f m b x z (q i) (A i) := by
  refine ⟨fun i => Classical.epsilon (Adjoint f m b x z (q i)),?_⟩
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt (zero_lt_one.trans hf.left)]
    with i hi hs
  have hg := peak_mono (m := m) (b := b) hi hx
  exact Classical.epsilon_spec (moment_exists (f.low hi (hs.trans hg)) hs.le hg
    (f.pc _).continuous.continuousOn (f.vc _).continuous.continuousOn)

theorem Path.dist (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ i in l,
      (∀ t ∈ Icc 0 (Tuning.peak m b (q i) x), mass m (q i).1 ≤ K*(f.p (q i) t - f.lo m b (q i) z t)) ∧
      f.p (q i) (Tuning.peak m b (q i) x) - f.lo m b (q i) z (Tuning.peak m b (q i) x) ≤ 2*mass m (q i).1 := by
  obtain ⟨K,hK,hB⟩ := h.bounded f.smooth_v.continuous
  refine ⟨K,hK,?_⟩
  have hv := h.band f.smooth_v.continuous (by norm_num : (0:ℝ) < 1/2) (h.peak m b x) (h.peak m b z)
  rw [hf.slope] at hv
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt (zero_lt_one.trans hf.left),
    (h.peak m b z).eventually_lt_const hf.right, hB, hv,
    (slow_lim m h.zero).eventually_lt_const (sub_pos.mpr hx)] with i hi hs ht hK' hV hslow
  have hST := peak_mono (m := m) (b := b) hi hx
  have hp := mass_pos m hi
  have hN := f.low hi (hs.trans hST)
  have hk : 0 < K := zero_lt_one.trans hK
  have hgap : Tuning.peak m b (q i) x + mass m (q i).1/K ≤ Tuning.peak m b (q i) z := by
    apply le_trans (add_le_add_right (div_le_self hp.le hK.le) _)
    unfold Tuning.peak mass
    nlinarith [mul_lt_mul_of_pos_left hslow (rho_pos m hi)]
  constructor
  · intro t ht'
    have H := hN.dist_ge hp (f.pc _).continuous.continuousOn hk ht'.1
      (le_trans (add_le_add_left ht'.2 _) hgap) (by
        intro u hu
        have hu' := hK' u ⟨ht'.1.trans hu.1.le,hu.2.le.trans ht.le⟩
        exact ⟨_,f.pd _ u, (le_abs_self _).trans hu'⟩)
    simpa [mul_comm] using (div_le_iff₀ hk).mp H
  · have H := hN.dist_le hp (f.pc _).continuous.continuousOn (by norm_num : (0:ℝ)<1/2)
      ⟨hs.le,hST.le⟩ (by
        intro u hu
        have hu' := abs_lt.mp (hV u ⟨hu.1.le,hu.2.le⟩)
        exact ⟨_,f.pd _ u,by linarith⟩)
    linarith

theorem Path.gap (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z) :
    Tendsto (fun i => (f.p (q i) (Tuning.peak m b (q i) x)-f.lo m b (q i) z (Tuning.peak m b (q i) x)) /
      rho m (q i).1) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := h.dist hf m hx
  have hz : Tendsto (fun i => 2*slow m (q i).1) l (𝓝 0) := by
    simpa using (slow_lim m h.zero).const_mul 2
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt (zero_lt_one.trans hf.left),hh]
    with i hi hs H
  have hST := peak_mono (m := m) (b := b) hi hx
  have hr := (f.low hi (hs.trans hST)).below _ ⟨hs.le,hST⟩
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (sub_pos.mpr hr) (rho_pos m hi))]
  apply (div_le_iff₀ (rho_pos m hi)).mpr
  simpa [mass,mul_assoc,mul_left_comm,mul_comm] using H.2

def Family.gap (f : Family) (m : ℕ) (b x z : ℝ) (q : Param) :=
  f.p q (Tuning.peak m b q x)-f.lo m b q z (Tuning.peak m b q x)

def Family.separation (f : Family) (m : ℕ) (b x z : ℝ) (q : Param) :=
  f.lo m b q x 0-f.lo m b q z 0

theorem Path.log_gap (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z) :
    Tendsto (fun i => slow m (q i).1 * Real.log (f.gap m b x z (q i))) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := h.dist hf m hx
  have hk := zero_lt_one.trans hK
  have he (C : ℝ) : Tendsto (fun i => slow m (q i).1 * (Real.log (mass m (q i).1)+C))
      l (𝓝 0) := by
    simpa only [mul_add,zero_mul,add_zero] using (log_lim m h.zero).add ((slow_lim m h.zero).mul_const C)
  have H : ∀ᶠ i in l,
      Real.log (mass m (q i).1)-Real.log K ≤ Real.log (f.gap m b x z (q i)) ∧
      Real.log (f.gap m b x z (q i)) ≤ Real.log (mass m (q i).1)+Real.log 2 := by
    filter_upwards [h.pos,(h.peak m b x).eventually_const_lt (zero_lt_one.trans hf.left),hh]
      with i hi hs H
    have hp := mass_pos m hi
    have hlo : mass m (q i).1/K ≤ f.gap m b x z (q i) :=
      (div_le_iff₀ hk).mpr (by simpa [Family.gap,mul_comm] using H.1 _ ⟨hs.le,le_rfl⟩)
    constructor
    · rw [←Real.log_div hp.ne' hk.ne']
      exact Real.log_le_log (div_pos hp hk) hlo
    · rw [←Real.log_mul hp.ne' (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.log_le_log ((div_pos hp hk).trans_le hlo) (by simpa [Family.gap,mul_comm] using H.2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (he (-Real.log K)) (he (Real.log 2))
  · filter_upwards [H,h.pos] with i hi hp
    simpa [sub_eq_add_neg] using mul_le_mul_of_nonneg_left hi.1 (slow_pos m hp).le
  · filter_upwards [H,h.pos] with i hi hp
    exact mul_le_mul_of_nonneg_left hi.2 (slow_pos m hp).le

theorem Path.precision (h : Path l q y) (hf : Shape f y b) (m : ℕ) (hx : x < z)
    {A : I → ℝ → ℝ} (ha : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => slow m (q i).1 * Real.log (f.separation m b x z (q i)) +
      A i (Tuning.peak m b (q i) x) / rho m (q i).1) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := h.dist hf m hx
  let G := fun i => f.p (q i) 0-f.lo m b (q i) z 0
  have hg : Tendsto G l (𝓝 (f.p (0,y) 0-f.p (0,y) 1)) :=
    (h.eval f.smooth.continuous tendsto_const_nhds).sub (h.bottom_lim hf m z)
  have hg' : Tendsto (fun i => slow m (q i).1 * Real.log (G i)) l (𝓝 0) := by
    simpa using (slow_lim m h.zero).mul (hg.log (sub_pos.mpr hf.depth).ne')
  let B := fun i => slow m (q i).1 * Real.log (f.separation m b x z (q i)) +
    A i (Tuning.peak m b (q i) x) / rho m (q i).1
  let U := fun i => slow m (q i).1 * Real.log (G i) -
    2*(slow m (q i).1 * Real.log (f.gap m b x z (q i)))
  have hu : Tendsto U l (𝓝 0) := by
    simpa [U] using hg'.sub ((h.log_gap hf m hx).const_mul 2)
  have hb : Tendsto (fun i => K*(f.gap m b x z (q i) / rho m (q i).1)) l (𝓝 0) := by
    simpa only [Family.gap,mul_zero] using (h.gap hf m hx).const_mul K
  have hl : Tendsto (fun i => B i+U i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [h.pos,(h.peak m b x).eventually_const_lt (zero_lt_one.trans hf.left),
      hh,ha] with i hi hs hd hA
    have hst := peak_mono (m := m) (b := b) hi hx
    have hr := rho_pos m hi
    have H := chord (mass_pos m hi) hs.le hst (f.pc _).continuous.continuousOn
      (fun t _ => f.pd _ t) (f.low hi hs) (f.low hi (hs.trans hst)) hA
      (zero_lt_one.trans hK).le hd.1
    have heq : (B i+U i)*rho m (q i).1 =
        mass m (q i).1*Real.log (f.separation m b x z (q i)) +
        mass m (q i).1*Real.log (G i) + A i (Tuning.peak m b (q i) x) -
        2*mass m (q i).1 * Real.log (f.gap m b x z (q i)) := by
      unfold B U mass
      field_simp
      ring
    rw [Real.norm_eq_abs,←mul_div_assoc, le_div_iff₀ hr,←abs_of_pos hr,←abs_mul,heq]
    exact H
  simpa only [add_sub_cancel_right,sub_zero] using hl.sub hu

end Thirteen.Classic.Tuning
