module

public import Thirteen.Factory.Core

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open scoped BigOperators
section


open Set Filter Topology
variable {f : Family} {m : ℕ} {B a : ℝ} {q : ℕ → Param} {s : ℕ → ℝ}

theorem Path.peak_lim (hq : Path atTop q (0,0)) {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun i => Tuning.peak m B (q i) (s i)) atTop (𝓝 B) := by
  simpa [Tuning.peak] using ((rho_lim m hq.zero).mul hs).const_add B

theorem Path.peak_value (hq : Path atTop q (0,0)) {x : ℝ} (hx : 0 < x)
    (hs : Tendsto s atTop (𝓝 x)) (hf : ∀ q, f.p q B = 0) (hd : f.v (0,0,0) B = 1) :
    Tendsto (fun i => f.p (q i) (Tuning.peak m B (q i) (s i))/rho m (q i).1)
      atTop (𝓝 x) := by
  let T := fun i => Tuning.peak m B (q i) (s i)
  have he : ∀ᶠ i in atTop, B < T i := by
    filter_upwards [hq.pos,hs.eventually (Ioi_mem_nhds hx)] with i h h'
    exact lt_add_of_pos_right _ (mul_pos (rho_pos _ h) h')
  let K := fun i => (f.p (q i) (T i) - f.p (q i) B)/(T i-B)
  have hk : Tendsto K atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro e h
    filter_upwards [he,hq.band f.smooth_v.continuous h (u := fun _ => B)
      tendsto_const_nhds (show Tendsto T atTop (𝓝 B) from hq.peak_lim hs)] with i h1 h2
    obtain ⟨z,hz,ez⟩ := exists_deriv_eq_slope (f.p (q i)) h1
      (f.pc _).continuous.continuousOn ((f.pc _).differentiable (by norm_num)).differentiableOn
    have hh := h2 z ⟨hz.1.le,hz.2.le⟩
    rw [hd] at hh
    change |deriv (f.p (q i)) z - 1| < e at hh
    rwa [ez] at hh
  have hh : Tendsto (fun i => K i*s i) atTop (𝓝 x) := by simpa using hk.mul hs
  apply hh.congr'
  filter_upwards [hq.pos,hs.eventually (Ioi_mem_nhds hx)] with i hi hi'
  have h := rho_pos m hi
  dsimp only [K,T,Tuning.peak]
  rw [hf,sub_zero,add_sub_cancel_left]
  field_simp

/-- Two elementary estimates away from and close to the peak. -/
theorem near_peak {P U : ℝ → ℝ} {h T : ℝ}
    (hh : 0 < h) (hu : Upper (mass m h) T P U) (ha : 0 ≤ T-h^2)
    (hlocal : ∀ t ∈ Icc (T-h^2) T, P t ≤ P T) :
    U (T-h^2)/rho m h - P T/rho m h ≤ 2*Real.sqrt h := by
  have hr := rho_pos m hh
  have hs := slow_pos m hh
  have hz := Real.sqrt_pos.2 hh
  have hd := hu.neg.minBound (mass_pos m hh) (m := -P T)
    (mul_pos hr hz) ⟨ha,sub_le_self _ (sq_nonneg h)⟩
    (fun t ht => neg_le_neg (hlocal t ht))
  change -P T - rho m h * Real.sqrt h - mass m h / (rho m h * Real.sqrt h) *
    (T-(T-h^2)) ≤ -U (T-h^2) at hd
  have e : mass m h / (rho m h * Real.sqrt h) * (T-(T-h^2)) = rho m h * Real.sqrt h := by
    rw [mass,rho_slow]
    field_simp
    rw [Real.sq_sqrt hh.le]
    ring
  rw [e] at hd
  rw [← sub_div,div_le_iff₀ hr]
  linarith


theorem Path.peak_gap (hq : Path atTop q (0,0)) {T : ℕ → ℝ} (hT : Tendsto T atTop (𝓝 B))
    (ha : 0 ≤ a) (hab : a < B) (hB : B < 2)
    (hf : f.p (0,0,0) B = 0) (hd : f.v (0,0,0) B = 1)
    (hneg : ∀ t ∈ Ico a B, f.p (0,0,0) t < 0) :
    ∀ᶠ i in atTop, a ≤ T i-(q i).1^2 ∧
      (∀ t ∈ Icc a (T i-(q i).1^2), f.p (q i) t + (q i).1^2/2 ≤ f.p (q i) (T i)) ∧
      (∀ t ∈ Icc (T i-(q i).1^2) (T i), f.p (q i) t ≤ f.p (q i) (T i)) := by
  have e : ∀ᶠ z : Param × ℝ in 𝓝 ((0,0,0),B), 1/2 < f.v z.1 z.2 :=
    (f.smooth_v.continuous.tendsto _).eventually (Ioi_mem_nhds (by norm_num [Function.uncurry,hd]))
  obtain ⟨d,hp,he⟩ := Metric.eventually_nhds_iff.mp e
  let u := max a (B-d/2)
  have hu : a ≤ u := le_max_left _ _
  have hu' : u < B := max_lt hab (by linarith)
  obtain ⟨M,hM,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu)
    (f.pc (0,0,0)).continuous.continuousOn
  let D := -f.p (0,0,0) M/3
  have hv : 0 < D := by dsimp [D]; linarith [hneg M ⟨hM.1,hM.2.trans_lt hu'⟩]
  have hh : Tendsto (fun i => T i-(q i).1^2) atTop (𝓝 B) := by
    simpa using hT.sub (hq.zero.pow 2)
  have hh' : Tendsto (fun i => f.p (q i) (T i) - (q i).1^2/2) atTop (𝓝 0) := by
    simpa [hf] using (hq.eval f.smooth.continuous hT).sub ((hq.zero.pow 2).div_const 2)
  filter_upwards [hh.eventually (Ioi_mem_nhds hu'),hh'.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hv)),
    hq.close f.smooth.continuous hv,Metric.tendsto_nhds.mp hq.lim d hp,
    hT.eventually (Iio_mem_nhds (show B < B+d by linarith))] with i e1 e2 e3 e4 e5
  have e0 : ∀ t ∈ Icc u (T i), f.p (q i) t + (T i-t)/2 ≤ f.p (q i) (T i) := by
    intro t ht
    have es : f.p (q i) t - t/2 ≤ f.p (q i) (T i) - T i/2 := by
      apply rise ht.2 ((f.pc _).continuous.continuousOn.sub (continuousOn_id.div_const 2))
      intro v hv
      have kk : dist (q i,v) ((0,0,0),B) < d := by
        rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
        refine ⟨e4,?_⟩
        constructor <;> linarith [le_max_right a (B-d/2), ht.1, hv.1, hv.2]
      exact ⟨_,(f.pd (q i) v).sub ((hasDerivAt_id v).div_const 2),sub_nonneg.mpr (he kk).le⟩
    linarith
  refine ⟨hu.trans e1.le,?_,?_⟩
  · intro t ht
    rcases le_total u t with hh | hh
    · linarith [e0 t ⟨hh,ht.2.trans (sub_le_self _ (sq_nonneg _))⟩,ht.2]
    · have hk : f.p (0,0,0) t ≤ f.p (0,0,0) M := hm ⟨ht.1,hh⟩
      have hp := (abs_lt.mp (e3 t ⟨ha.trans ht.1,hh.trans (hu'.trans hB).le⟩)).2
      dsimp only [D] at hv e2 hp
      linarith
  · intro t ht
    linarith [e0 t ⟨e1.le.trans ht.1,ht.2⟩,ht.2]


theorem far_peak {P U : ℝ → ℝ} {h T : ℝ} (hh : 0 < h) (hu : Upper (mass m h) T P U)
    (ha : 0 ≤ a) (ht : a ≤ T-h^2)
    (hfar : ∀ t ∈ Icc a (T-h^2), P t + h^2/2 ≤ P T) :
    U a/rho m h - U (T-h^2)/rho m h ≤ (T-h^2-a)*2*h^(2*m+1) := by
  have hr := rho_pos m hh
  have hs := slow_pos m hh
  have he := sub_le_self T (sq_nonneg h)
  have hf := mkFlow hh hu ha (ht.trans he) le_rfl
  have hlocal := (hf.sub le_rfl ht he).slow (by positivity : 0 < h*h^2/(2*rho m h)) (by
    intro t h'
    have h₁ := hf.first ⟨h'.1.le,h'.2.le.trans he⟩
    change U T/rho m h ≤ U t/rho m h at h₁
    rw [hu.peak,div_le_div_iff_of_pos_right hr] at h₁
    have h₂ := hfar t ⟨h'.1.le,h'.2.le⟩
    field_simp
    linarith)
  refine hlocal.trans_eq ?_
  rw [rho,show 2*m+4 = (2*m+1)+3 by omega,pow_add]
  field_simp

theorem peak_transfer (ha : 0 ≤ a) (hab : a < B) (hB : B < 2) (hf : ∀ q, f.p q B = 0)
    (hd : f.v (0,0) B = 1) (hneg : ∀ t ∈ Ico a B, f.p (0,0) t < 0)
    (hq : Path atTop q (0,0)) {x : ℝ} (hx : 0 < x) (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun i => f.hi m B (q i) (s i) a / rho m (q i).1) atTop (𝓝 x) := by
  let T := fun i => peak m B (q i) (s i)
  have ht : Tendsto T atTop (𝓝 B) := hq.peak_lim hs
  let u := fun i => f.hi m B (q i) (s i) a / rho m (q i).1
  let p := fun i => f.p (q i) (T i) / rho m (q i).1
  let r := fun i => (T i-(q i).1^2-a)*2*(q i).1^(2*m+1) + 2*Real.sqrt (q i).1
  have hp : Tendsto p atTop (𝓝 x) := hq.peak_value hx hs hf hd
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (((((ht.sub (hq.zero.pow 2)).sub_const a).mul_const 2).mul
      (hq.zero.pow (2*m+1))).add (hq.zero.sqrt.const_mul 2))
  have he : ∀ᶠ i in atTop, 0 ≤ u i-p i ∧ u i-p i ≤ r i := by
    filter_upwards [hq.pos,hq.peak_gap ht ha hab hB (hf _) hd hneg] with i hi hgap
    have hm := hgap.1.trans_lt (sub_lt_self _ (sq_pos_of_pos hi))
    have hu := f.up hi (ha.trans_lt hm)
    have e := (mkFlow hi hu ha hm.le le_rfl).nonneg
    rw [hu.peak] at e
    refine ⟨e,?_⟩
    have h₁ := near_peak hi hu (ha.trans hgap.1) hgap.2.2
    have h₂ := far_peak hi hu ha hgap.1 hgap.2.1
    dsimp only [u,p,r,T] at *
    linarith
  have hz := squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) hr
  simpa [u] using hz.add hp

end
end Thirteen.Classic.Tuning
