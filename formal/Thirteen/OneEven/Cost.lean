module

public import Thirteen.OneEven.Crest

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning

/-- A lower variation forces a positive action, by integrating
the inequality \((L'-c)^2\ge 0\) on the indicated interval. -/
theorem energy_cost {μ S T u v c : ℝ} {P V L A : ℝ → ℝ}
    (hl : Lower μ T P L) (ha : Moment μ S P V L A) (ht : S < T)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ S)
    (hc : Continuous P) (hd : ∀ t, HasDerivAt P (V t) t) :
    2*c*(L v-L u)-c^2*(v-u) ≤
      A S - μ*Real.log (P S-L S) + μ*Real.log (P 0-L 0) := by
  let R := fun t => P t - L t
  have hr (t : ℝ) (h : t ∈ Icc 0 S) : R t ≠ 0 := (sub_pos.mpr (hl.below t ⟨h.1,h.2.trans_lt ht⟩)).ne'
  have hlc := hl.cont.mono (Icc_subset_Icc le_rfl ht.le)
  let E := fun t => A t - μ*Real.log (R t)
  have hec : ContinuousOn E (Icc 0 S) :=
    ha.cont.sub (continuousOn_const.mul ((hc.continuousOn.sub hlc).log hr))
  have H (k x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ S) :
      2*k*(L y-L x)-k^2*(y-x) ≤ E y - E x := by
    let F := fun t => E t - (2*k)*L t + k^2*t
    have hfc : ContinuousOn F (Icc 0 S) :=
      (hec.sub (continuousOn_const.mul hlc)).add (continuousOn_const.mul continuousOn_id)
    have hh : F x ≤ F y := by
      apply rise hxy (hfc.mono (Icc_subset_Icc hx hy))
      intro t h
      have h' : t ∈ Ioo 0 S := ⟨hx.trans_lt h.1,h.2.trans_le hy⟩
      have d := hl.deriv t ⟨h'.1,h'.2.trans ht⟩
      have dr := ((hd t).sub d).log (hr t ⟨h'.1.le,h'.2.le⟩)
      refine ⟨(μ/(P t-L t)-k)^2,?_,sq_nonneg _⟩
      refine ((((ha.deriv t h').sub (dr.const_mul μ)).sub (d.const_mul (2*k))).add
        ((hasDerivAt_id' t).const_mul (k^2))).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    dsimp only [F] at hh
    linarith
  have h₁ := H 0 0 u le_rfl hu (huv.trans hv)
  have h₂ := H c u v hu huv hv
  have h₃ := H 0 v S (hu.trans huv) hv le_rfl
  dsimp only [E,R] at h₁ h₂ h₃
  rw [ha.at_zero] at h₁
  linarith

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs}
  {f : Family} {b a x z u v K c : ℝ} {m : ℕ}

def cost (f : Family) (m : ℕ) (b x z : ℝ) (p : Param) :=
  -mass m p.1*Real.log (f.separation m b x z p)

theorem measured (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z)
    {A : I → ℝ → ℝ} (ha : ∀ᶠ i in l, Adjoint f m b x z (q i) (A i)) :
    Tendsto (fun i => A i (Tuning.peak m b (q i) x)-cost f m b x z (q i)) l (𝓝 0) := by
  have H := (rho_lim m h.zero).mul (path_precision h hf m hx ha)
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [h.pos] with i hi
  have hr := (rho_pos m hi).ne'
  dsimp [cost,mass]
  field_simp
  ring

theorem lower_cost (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < b)
    (hb : K < 2*c*(floor (f.p (0,y)) v b - floor (f.p (0,y)) u b)-c^2*(v-u)) :
    ∀ᶠ i in l, K < cost f m b x z (q i) := by
  obtain ⟨A,hA⟩ := path_adjoint h hf m hx
  let T := fun i => Tuning.peak m b (q i) x
  let L := fun i => f.lo m b (q i) z
  let E := fun i => A i (T i) - mass m (q i).1*Real.log (f.gap m b x z (q i)) +
    mass m (q i).1*Real.log (f.p (q i) 0-L i 0)
  have hlog : Tendsto (fun i => mass m (q i).1*Real.log (f.gap m b x z (q i))) l (𝓝 0) := by
    simpa only [mass,mul_assoc,mul_zero] using (rho_lim m h.zero).mul (path_log_gap h hf m hx)
  have hG : Tendsto (fun i => f.p (q i) 0-L i 0) l
      (𝓝 (f.p (0,y) 0 - floor (f.p (0,y)) 0 b)) :=
    (h.eval f.smooth.continuous tendsto_const_nhds).sub (track h f m z le_rfl hf.pos hf.right)
  have he : Tendsto (fun i => E i - cost f m b x z (q i)) l (𝓝 0) := by
    have H := ((measured h hf m hx hA).sub hlog).add ((mass_lim m h.zero).mul
      (hG.log (sub_pos.mpr hf.depth).ne'))
    simp only [sub_zero,zero_mul,add_zero] at H
    exact H.congr (by intro i; dsimp only [E,T]; ring)
  have h₁ := track h f m z hu (huv.trans_lt hv) hf.right
  have h₂ := track h f m z (hu.trans huv) hv hf.right
  have h₃ := ((((h₂.sub h₁).const_mul (2*c)).sub_const (c^2*(v-u))).sub he)
  rw [sub_zero] at h₃
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hv,hA,h₃.eventually_const_lt hb]
    with i hi hS hiA hiC
  have hST := peak_mono (m := m) (b := b) hi hx
  have hT' := (hu.trans huv).trans_lt (hS.trans hST)
  have hz := energy_cost (c := c) (f.low hi hT') hiA hST hu huv hS.le (f.pc _).continuous (f.pd _)
  change 2*c*(f.lo m b (q i) z v-f.lo m b (q i) z u)-c^2*(v-u) ≤ E i at hz
  linarith

theorem upper_cost (h : Path l q y) (hf : Crest f y b) (m : ℕ) (hx : x < z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < b) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ t ∈ Icc 0 2, t < u ∨ v < t → |f.v (0,y) t| ≤ B)
    (hnear : ∀ t ∈ Icc u v, |f.v (0,y) t| ≤ c)
    (hb : (B+1)*(f.p (0,y) b - floor (f.p (0,y)) 0 b)
      +(c+1)*(floor (f.p (0,y)) v b - floor (f.p (0,y)) u b) < K) :
    ∀ᶠ i in l, cost f m b x z (q i) < K := by
  obtain ⟨A,hA⟩ := path_adjoint h hf m hx
  have h₁ := track h f m z hu (huv.trans_lt hv) hf.right
  have h₂ := track h f m z (hu.trans huv) hv hf.right
  have h₃ := track h f m z le_rfl hf.pos hf.right
  have h₄ := h.eval f.smooth.continuous (h.peak m b x)
  have h₅ := (((h₄.sub h₃).const_mul (B+1)).add
    ((h₂.sub h₁).const_mul (c+1))).sub (measured h hf m hx hA)
  rw [sub_zero] at h₅
  filter_upwards [h.pos,(h.peak m b x).eventually_const_lt hv,hA,h₅.eventually_lt_const hb,
    (h.peak m b x).eventually_lt_const hf.right,h.close f.smooth_v.continuous zero_lt_one]
    with i hi hS hiA hiC hs' hd
  let S := Tuning.peak m b (q i) x
  let L := f.lo m b (q i) z
  have hST := peak_mono (m := m) (b := b) hi hx
  have hS' : 0 ≤ S := (hu.trans huv).trans hS.le
  have hl := f.low hi (hS'.trans_lt hST)
  have hμ := mass_pos m hi
  have H (w r e : ℝ) (hw : 0 ≤ w) (hwr : w ≤ r) (hr : r ≤ S)
      (he : ∀ t ∈ Ioo w r, |f.v (0,y) t| ≤ e) :
      A i r - A i w ≤ (e+1)*(L r-L w) := by
    have hh := Moment.delta hl hμ hiA hw hwr hr hST.le (k := 0) (K := e+1) (by
      intro t ht
      have hd' := hd t ⟨hw.trans ht.1.le,ht.2.le.trans (hr.trans hs'.le)⟩
      rw [sub_zero]
      linarith [abs_sub_abs_le_abs_sub (f.v (q i) t) (f.v (0,y) t),he _ ht])
    simpa only [zero_mul,sub_zero] using (abs_le.mp hh).2
  have ha' := H 0 u B le_rfl hu (huv.trans hS.le) (fun t ht =>
    hfar t ⟨ht.1.le,ht.2.le.trans (huv.trans (hS.le.trans hs'.le))⟩ (Or.inl ht.2))
  have hb' := H u v c hu huv hS.le (fun t ht => hnear t ⟨ht.1.le,ht.2.le⟩)
  have hc' := H v S B (hu.trans huv) hS.le le_rfl (fun t ht =>
    hfar t ⟨(hu.trans huv).trans ht.1.le,ht.2.le.trans hs'.le⟩ (Or.inr ht.1))
  have hmon : L u ≤ L v :=
    (hl.mono hμ).monotoneOn ⟨hu,(huv.trans hS.le).trans hST.le⟩
      ⟨hu.trans huv,hS.le.trans hST.le⟩ huv
  have hup : L S < f.p (q i) S := hl.below S ⟨hS',hST⟩
  rw [Moment.at_zero hiA] at ha'
  change (B+1)*(f.p (q i) S-L 0)+(c+1)*(L v-L u) - (A i S-cost f m b x z (q i)) < K at hiC
  nlinarith only [ha',hb',hc',hmon,hup,hB,hiC]

end Thirteen.Classic.OneEven
