module

public import Thirteen.Tuning.Mate
public import Thirteen.Tuning.Rectangle

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs}
  {b : ℝ} {f : Family} {m : ℕ} {a x z : ℝ}

def floor (p : ℝ → ℝ) (a b : ℝ) := sInf (p '' Icc a b)

theorem attained {p : ℝ → ℝ} (hp : Continuous p) (h : a ≤ b) :
    ∃ u ∈ Icc a b, p u = floor p a b ∧ ∀ t ∈ Icc a b, floor p a b ≤ p t := by
  obtain ⟨u,hu,hc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) hp.continuousOn
  have hm : IsLeast (p '' Icc a b) (p u) :=
    ⟨⟨u,hu,rfl⟩,by rintro _ ⟨t,ht,rfl⟩; exact hc ht⟩
  rw [floor,hm.csInf_eq]
  exact ⟨u,hu,rfl,fun _ ht => hc ht⟩

theorem floor_le {p : ℝ → ℝ} (hp : Continuous p) (h : x ∈ Icc a b) :
    floor p a b ≤ p x := (attained hp (h.1.trans h.2)).choose_spec.2.2 x h

theorem le_floor {p : ℝ → ℝ} (hp : Continuous p) (h : a ≤ b)
    (hx : ∀ t ∈ Icc a b, x ≤ p t) : x ≤ floor p a b := by
  obtain ⟨u,hu,e,_⟩ := attained hp h
  exact (hx _ hu).trans_eq e

/-- The smallest limiting value on the remaining time interval. -/
theorem track (h : Path l q y) (f : Family) (m : ℕ) (s : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) :
    Tendsto (fun i => f.lo m b (q i) s a) l (𝓝 (floor (f.p (0,y)) a b)) := by
  let T := fun i => Tuning.peak m b (q i) s
  let d := floor (f.p (0,y)) a b
  obtain ⟨u,hu,heq,hmin⟩ := attained (f.pc (0,y)).continuous hab.le
  have hu' : Tendsto (fun i => min u (T i)) l (𝓝 u) := by
    simpa only [min_eq_left hu.2] using (tendsto_const_nhds (x := u)).min (h.peak m b s)
  have hv : Tendsto (fun i => f.p (q i) (min u (T i))) l (𝓝 d) :=
    by simpa only [heq] using h.eval f.smooth.continuous hu'
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he' : 0 < e/4 := by positivity
  filter_upwards [h.pos,(h.peak m b s).eventually_const_lt hab,
    (h.peak m b s).eventually_lt_const hb,h.close f.smooth.continuous he',
    h.band f.smooth.continuous he' tendsto_const_nhds (h.peak m b s),
    hv.eventually_lt_const (lt_add_of_pos_right _ he),
    (mass_lim m h.zero).eventually_lt_const (mul_pos he' he')]
    with i hi hT hT' hc hc' hv' hμ
  have hp := mass_pos m hi
  have hn := f.low hi (ha.trans_lt hT)
  have hui : min u (T i) ∈ Icc a (T i) := ⟨le_min hu.1 hT.le,min_le_right _ _⟩
  have hhi := (hn.upperBound hp ha hui).trans_lt hv'
  have hm (v : ℝ) (hz : v ∈ Icc a (T i)) : d-e/4 ≤ f.p (q i) v := by
    rcases le_total v b with h₁ | h₁
    · have h₂ := abs_lt.mp (hc v ⟨ha.trans hz.1,h₁.trans hb.le⟩)
      have h₃ : d ≤ f.p (0,y) v := hmin v ⟨hz.1,h₁⟩
      linarith
    · have h₂ := abs_lt.mp (hc' v ⟨h₁,hz.2⟩)
      have h₃ : d ≤ f.p (0,y) b := hmin b ⟨hab.le,le_rfl⟩
      linarith
  have hlow := hn.minBound hp he' ⟨ha,hT.le⟩ hm
  have hk := (div_lt_iff₀ he').mpr hμ
  have hmul : mass m (q i).1/(e/4)*(Tuning.peak m b (q i) s-a) < e/2 := by
    nlinarith [div_pos hp he']
  change |f.lo m b (q i) s a-d| < e
  rw [abs_lt]
  constructor <;> linarith

structure Crest (f : Family) (y : Knobs) (b : ℝ) : Prop where
  pos : 0 < b
  right : b < 2
  depth : floor (f.p (0,y)) 0 b < f.p (0,y) 0
  slope : f.v (0,y) b = 1

theorem path_adjoint (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z) :
    ∃ A : I → ℝ → ℝ, ∀ᶠ i in l, Adjoint f m b x z (q i) (A i) := by
  refine ⟨fun i => Classical.epsilon (Adjoint f m b x z (q i)),?_⟩
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.pos]
    with i hi hs
  have hg := peak_mono (m := m) (b := b) hi hx
  exact Classical.epsilon_spec (moment_exists (f.low hi (hs.trans hg)) hs.le hg
    (f.pc _).continuous.continuousOn (f.vc _).continuous.continuousOn)

theorem path_dist (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ i in l,
      (∀ t ∈ Icc 0 (Tuning.peak m b (q i) x), mass m (q i).1 ≤ K*(f.p (q i) t - f.lo m b (q i) z t)) ∧
      f.p (q i) (Tuning.peak m b (q i) x) - f.lo m b (q i) z (Tuning.peak m b (q i) x) ≤ 2*mass m (q i).1 := by
  obtain ⟨K,hK,hB⟩ := h.bounded f.smooth_v.continuous
  refine ⟨K,hK,?_⟩
  have hv := h.band f.smooth_v.continuous (by norm_num : (0:ℝ) < 1/2) (h.peak m b x) (h.peak m b z)
  rw [hf.slope] at hv
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.pos,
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

theorem path_gap (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z) :
    Tendsto (fun i => (f.p (q i) (Tuning.peak m b (q i) x)-f.lo m b (q i) z (Tuning.peak m b (q i) x)) /
      rho m (q i).1) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := path_dist h hf m hx
  have hz : Tendsto (fun i => 2*slow m (q i).1) l (𝓝 0) := by
    simpa using (slow_lim m h.zero).const_mul 2
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.pos,hh]
    with i hi hs H
  have hST := peak_mono (m := m) (b := b) hi hx
  have hr := (f.low hi (hs.trans hST)).below _ ⟨hs.le,hST⟩
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (sub_pos.mpr hr) (rho_pos m hi))]
  apply (div_le_iff₀ (rho_pos m hi)).mpr
  simpa [mass,mul_assoc,mul_left_comm,mul_comm] using H.2

theorem path_log_gap (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z) :
    Tendsto (fun i => slow m (q i).1 * Real.log (f.gap m b x z (q i))) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := path_dist h hf m hx
  have hk := zero_lt_one.trans hK
  have he (C : ℝ) : Tendsto (fun i => slow m (q i).1 * (Real.log (mass m (q i).1)+C))
      l (𝓝 0) := by
    simpa only [mul_add,zero_mul,add_zero] using (log_lim m h.zero).add ((slow_lim m h.zero).mul_const C)
  have H : ∀ᶠ i in l,
      Real.log (mass m (q i).1)-Real.log K ≤ Real.log (f.gap m b x z (q i)) ∧
      Real.log (f.gap m b x z (q i)) ≤ Real.log (mass m (q i).1)+Real.log 2 := by
    filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.pos,hh]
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

theorem path_precision (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z)
    {A : I → ℝ → ℝ} (ha : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => slow m (q i).1 * Real.log (f.separation m b x z (q i)) +
      A i (Tuning.peak m b (q i) x) / rho m (q i).1) l (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := path_dist h hf m hx
  let G := fun i => f.p (q i) 0-f.lo m b (q i) z 0
  have hg : Tendsto G l (𝓝 (f.p (0,y) 0-floor (f.p (0,y)) 0 b)) :=
    (h.eval f.smooth.continuous tendsto_const_nhds).sub (track h f m z le_rfl hf.pos hf.right)
  have hg' : Tendsto (fun i => slow m (q i).1 * Real.log (G i)) l (𝓝 0) := by
    simpa using (slow_lim m h.zero).mul (hg.log (sub_pos.mpr hf.depth).ne')
  let B := fun i => slow m (q i).1 * Real.log (f.separation m b x z (q i)) +
    A i (Tuning.peak m b (q i) x) / rho m (q i).1
  let U := fun i => slow m (q i).1 * Real.log (G i) -
    2*(slow m (q i).1 * Real.log (f.gap m b x z (q i)))
  have hu : Tendsto U l (𝓝 0) := by
    simpa [U] using hg'.sub ((path_log_gap h hf m hx).const_mul 2)
  have hb : Tendsto (fun i => K*(f.gap m b x z (q i) / rho m (q i).1)) l (𝓝 0) := by
    simpa only [Family.gap,mul_zero] using (path_gap h hf m hx).const_mul K
  have hl : Tendsto (fun i => B i+U i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hf.pos,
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

theorem path_local_mean (h : Path l q y) (hf : Crest f y b) {u v : I → ℝ}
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

theorem path_profile_delta (h : Path l q y) (hf : Crest f y b) (m : ℕ) (ha : a < x) :
    Tendsto (fun i => (f.p (q i) (Tuning.peak m b (q i) x) -
      f.p (q i) (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  apply path_local_mean h hf (h.peak m b a) (h.peak m b x) (G := fun _ t => t)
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

theorem path_lower_delta (h : Path l q y) (hf : Crest f y b) (m : ℕ)
    (ha : a < x) (hx : x < z) :
    Tendsto (fun i => (f.lo m b (q i) z (Tuning.peak m b (q i) x) -
      f.lo m b (q i) z (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  have H := ((path_profile_delta h hf m ha).sub (path_gap h hf m hx)).add (path_gap h hf m (ha.trans hx))
  rw [sub_zero,add_zero] at H
  exact H.congr (fun _ => by ring)

theorem path_moment_delta (h : Path l q y) (hf : Crest f y b) (m : ℕ)
    (ha : a < x) (hx : x < z)
    {A : I → ℝ → ℝ} (hA : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => (A i (Tuning.peak m b (q i) x) -
      A i (Tuning.peak m b (q i) a)) / rho m (q i).1) l (𝓝 (x-a)) := by
  refine path_local_mean h hf (h.peak m b a) (h.peak m b x) ?_ (path_lower_delta h hf m ha hx)
  filter_upwards [h.pos,(h.peak m b a).eventually_const_lt hf.pos,hA]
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

theorem path_ratio (h : Path l q y) (hf : Crest f y b) (m : ℕ)
    (ha : a < x) (hx : x < z) :
    Tendsto (fun i => slow m (q i).1 * (Real.log (f.separation m b x z (q i)) -
      Real.log (f.separation m b a z (q i)))) l (𝓝 (a-x)) := by
  obtain ⟨A,hA⟩ := path_adjoint h hf m hx
  have hB : ∀ᶠ i in l, Adjoint f m b a z (q i) (A i) := by
    filter_upwards [h.pos,hA] with i hi hA'
    exact Moment.mono hA' (peak_mono hi ha).le
  have H := ((path_precision h hf m hx hA).sub (path_precision h hf m (ha.trans hx) hB)).sub
    (path_moment_delta h hf m ha hx hA)
  rw [sub_self,zero_sub,neg_sub] at H
  exact H.congr (fun _ => by ring)

variable {g : Family} {w : Knobs} {x' : ℝ}

theorem path_compare (h : Path l q w) (hf : Crest f w b) (hg : Crest g w b)
    (hm : ∀ i, Matched f g m b a z (q i)) (ha : 0 ≤ a)
    (hx : a < x) (hxy : x < x') (hy : x' < z) :
    ∀ᶠ i in l, g.lo m b (q i) x' 0 < f.lo m b (q i) x 0 := by
  have hu := path_ratio h hg m (hx.trans hxy) hy
  have hv := path_ratio h hf m hx (hxy.trans hy)
  filter_upwards [hu.eventually_lt hv (sub_lt_sub_left hxy a)] with i hi
  have hs := hm i
  have he : f.separation m b a z (q i) = g.separation m b a z (q i) := by
    simp only [Family.separation,hs.left,hs.right]
  rw [he] at hi
  have hlt : Real.log (g.separation m b x' z (q i)) < Real.log (f.separation m b x z (q i)) := by
    exact (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ (slow_pos m hs.pos)).mp hi)
  have hb := hf.pos
  have H := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log (g.sep_pos (m := m) hs.pos hb (ha.trans (hx.trans hxy).le) hy),
      Real.exp_log (f.sep_pos (m := m) hs.pos hb (ha.trans hx.le) (hxy.trans hy))] at H
  unfold Family.separation at H
  linarith [hs.right]

theorem path_mate (h : Path l q w) (hf : Crest f w b) (hg : Crest g w b)
    (hm : ∀ i, Matched f g m b a z (q i)) (ha : 0 ≤ a) (hx : x ∈ Ioo a z) :
    Tendsto (fun i => Mate f g m b a z (q i) x) l (𝓝 x) := by
  have hb := hf.pos
  have hm' (i : I) := (hm i).mate hb ha ⟨hx.1.le,hx.2.le⟩
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨v,h₁,h₂⟩ := exists_between (max_lt hu hx.1)
    have hv := (le_max_right _ _).trans_lt h₁
    filter_upwards [path_compare h hg hf (fun i => (hm i).symm) ha hv h₂ hx.2] with i hi
    obtain ⟨hi',he⟩ := hm' i
    by_contra! hle
    have hc := (g.low_anti (m := m) (hm i).pos hb).antitoneOn (ha.trans hi'.1) (ha.trans hv.le)
      (hle.trans ((le_max_left _ _).trans h₁.le))
    exact (not_le_of_gt hi) (he ▸ hc)
  · intro u hu
    obtain ⟨v,h₁,h₂⟩ := exists_between (lt_min hu hx.2)
    have hv := h₂.trans_le (min_le_right _ _)
    filter_upwards [path_compare h hf hg hm ha hx.1 h₁ hv] with i hi
    obtain ⟨hi',he⟩ := hm' i
    by_contra! hle
    have hc := (g.low_anti (m := m) (hm i).pos hb).antitoneOn
      (ha.trans (hx.1.trans h₁).le) (ha.trans hi'.1)
      ((h₂.le.trans (min_le_left _ _)).trans hle)
    exact (not_le_of_gt hi) (he ▸ hc)

end Thirteen.Classic.OneEven
