module

public import Thirteen.Tuning.Rectangle
public import Thirteen.Tuning.Endpoints
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning.Factory
open Set Filter Topology

variable {D m : ℕ} {u v : List Letter} (F : Factory D m u v) {a z : ℝ}

theorem first_lim (z : ℝ) {y : Knobs} (hy : y ∈ Knobs.square F.δ) :
    Tendsto (F.first z) (incoming y) (𝓝 (F.plus.p (0,y) 1-F.minus.p (0,y) 1)) :=
  ((incoming_path y).bottom_lim (F.shape₁ y hy) m z).sub
    ((incoming_path y).bottom_lim (F.shape₂ y hy) m z)

theorem second_lim (hz : a < z) {y : Knobs} (hy : y ∈ Knobs.square F.δ) :
    Tendsto (F.second a z) (incoming y) (𝓝 (F.plus.action F.b y-F.minus.action F.b y)) := by
  have H := ((incoming_path y).action (F.shape₂ y hy) m hz).sub
    ((incoming_path y).action (F.shape₁ y hy) m hz)
  rwa [neg_sub_neg] at H

/-- A simultaneous zero can be found inside any sufficiently small rectangle. -/
theorem small_root (ha : 0 < a) (hz : a < z) {r : ℝ} (hr : 0 < r) (hδ : r ≤ F.δ) :
    ∃ h ∈ Ioo 0 r, ∃ y ∈ Knobs.square r,
      F.first z (h,y) = 0 ∧ F.second a z (h,y) = 0 := by
  obtain ⟨c,hc,hc'⟩ := F.cross
  obtain ⟨d,hd,hd'⟩ := F.bottom
  let V := fun p => F.second a z p / c
  have hsub : Icc (-r) r ⊆ Icc (-F.δ) F.δ :=
    Icc_subset_Icc (neg_le_neg hδ) hδ
  have hV (t : ℝ) (ht : t ∈ Icc (-r) r) : Tendsto V (incoming (0,t)) (𝓝 t) := by
    have H := (F.second_lim hz (y := (0,t)) ⟨F.zero_square.1,hsub ht⟩).div_const c
    rw [hc' t (hsub ht)] at H
    simpa [V, hc, mul_comm] using H
  have hr' : -r ≤ r := by linarith
  obtain ⟨p,hp,hp'⟩ := vertical ((hV (-r) ⟨le_rfl,hr'⟩).eventually_lt_const (neg_neg_of_pos hr))
  obtain ⟨q,hq,hq'⟩ := vertical ((hV r ⟨hr',le_rfl⟩).eventually_const_lt hr)
  let e := min r (min p q)
  have he : 0 < e := lt_min hr (lt_min hp hq)
  have her : e ≤ r := min_le_left _ _
  have hep : e ≤ p := (min_le_right r _).trans (min_le_left _ _)
  have heq : e ≤ q := (min_le_right r _).trans (min_le_right _ _)
  have hU (x t : ℝ) (hx : x ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) :
      Tendsto (F.first z) (incoming (x,t)) (𝓝 (d*x)) := by
    have hh : (x,t) ∈ Knobs.square F.δ := ⟨hsub hx,hsub ht⟩
    simpa only [hd' _ hh] using F.first_lim z hh
  have hL := horizontal (P := fun u => F.first z u < 0) (b := r)
    (fun t ht => (hU (-e) t ⟨neg_le_neg her,by linarith⟩ ht).eventually_lt_const
      (mul_neg_of_pos_of_neg hd (neg_neg_of_pos he)))
  have hR := horizontal (P := fun u => 0 < F.first z u) (b := r)
    (fun t ht => (hU e t ⟨by linarith,her⟩ ht).eventually_const_lt (mul_pos hd he))
  have hheight : Tendsto (fun h => rho m h*z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (rho_lim m (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const z
  have H : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 r ∧ ∃ y ∈ Knobs.square r,
      F.first z (h,y) = 0 ∧ F.second a z (h,y) = 0 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
      hheight.eventually_lt_const F.δpos,hL,hR,hp',hq'] with h hh hhr hhg hl hu h₁ h₂
    have hhz : 0 < z := ha.trans hz
    obtain ⟨y,hy,hy₁,hy₂⟩ := rectangle (F.first_cont hh hhz.le)
      ((F.second_cont hh ha.le hz).div_const c) (F.first_mono hh hhz hhg.le)
      he hr (fun t ht => ⟨hl t ht,hu t ht⟩)
      (fun t ht => ⟨h₁ t (Icc_subset_Icc (neg_le_neg hep) hep ht),
                    h₂ t (Icc_subset_Icc (neg_le_neg heq) heq ht)⟩)
    exact ⟨⟨hh,hhr⟩,y,⟨Icc_subset_Icc (neg_le_neg her) her hy.1,hy.2⟩,
      hy₁,(div_eq_zero_iff.mp hy₂).resolve_right hc⟩
  exact H.exists

theorem calibration (ha : 0 < a) (hz : a < z) :
    ∃ q : ℕ → Param, Path atTop q (0,0) ∧ ∀ i, 0 < (q i).1 ∧
      F.plus.lo m F.b (q i) a 0 = F.minus.lo m F.b (q i) a 0 ∧
      F.plus.lo m F.b (q i) z 0 = F.minus.lo m F.b (q i) z 0 := by
  let S := {p : Param | 0 < p.1 ∧ F.first z p = 0 ∧ F.second a z p = 0}
  have H : (0,(0,0)) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro e he
    let r := min (e/2) F.δ
    have hr : 0 < r := lt_min (half_pos he) F.δpos
    have hle : r < e := lt_of_le_of_lt (min_le_left _ _) (half_lt_self he)
    obtain ⟨h,hh,y,hy,he₁,he₂⟩ := F.small_root ha hz hr (min_le_right _ _)
    refine ⟨(h,y),⟨hh.1,he₁,he₂⟩,?_⟩
    change y.1 ∈ Icc (-r) r ∧ y.2 ∈ Icc (-r) r at hy
    simp only [Prod.dist_eq,Real.dist_eq,zero_sub,abs_neg,max_lt_iff]
    exact ⟨by rw [abs_of_pos hh.1]; exact hh.2.trans hle,
      (abs_le.mpr hy.1).trans_lt hle,(abs_le.mpr hy.2).trans_lt hle⟩
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp H
  refine ⟨q,⟨ht,Eventually.of_forall (fun i => (hq i).1)⟩,?_⟩
  intro i
  obtain ⟨hh,h₁,h₂⟩ := hq i
  have he₁ : F.plus.lo m F.b (q i) z 0 = F.minus.lo m F.b (q i) z 0 := sub_eq_zero.mp h₁
  have he₂ : Real.log (F.minus.separation m F.b a z (q i)) =
      Real.log (F.plus.separation m F.b a z (q i)) :=
    mul_left_cancel₀ (mass_pos m hh).ne' (sub_eq_zero.mp h₂)
  have hsep := congrArg Real.exp he₂
  rw [Real.exp_log (F.minus.sep_pos (m := m) hh F.b_pos ha.le hz),
      Real.exp_log (F.plus.sep_pos (m := m) hh F.b_pos ha.le hz)] at hsep
  unfold Family.separation at hsep
  exact ⟨hh,by linarith,he₁⟩

end Thirteen.Classic.Tuning.Factory
