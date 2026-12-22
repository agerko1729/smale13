module

public import Thirteen.Tuning.Factory
public import Thirteen.Tuning.Bounds
public import Thirteen.Classic.Negation

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open scoped BigOperators
section


open Set Filter Topology

/-- Upper arc in scaled height. Time increases from the axis to the peak. -/
structure Flow (h a b : ℝ) (P U : ℝ → ℝ) : Prop where
  pos : 0 < h
  bound : a ≤ b
  cont : ContinuousOn U (Icc a b)
  anti : AntitoneOn U (Icc a b)
  above : ∀ t ∈ Ioo a b, P t < U t
  deriv : ∀ t ∈ Ioo a b, HasDerivAt U (-1/(h*(U t-P t))) t

variable {a b c e h T : ℝ} {P U : ℝ → ℝ}

theorem mkFlow {m : ℕ} (hh : 0 < h) (hu : Upper (mass m h) T P U)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Flow h a b (fun t => P t/rho m h) (fun t => U t/rho m h) := by
  have hr := rho_pos m hh
  have hs := slow_pos m hh
  have hi := Icc_subset_Icc ha hb
  have hj := Ioo_subset_Ioo ha hb
  refine ⟨hh,hab,(hu.cont.mono hi).div_const _,?_,?_,?_⟩
  · intro x hx y hy hxy
    have h := (hu.neg.mono (mass_pos m hh)).monotoneOn (hi hx) (hi hy) hxy
    exact div_le_div_of_nonneg_right (neg_le_neg_iff.mp h) hr.le
  · intro t ht
    exact div_lt_div_of_pos_right (hu.above t ⟨(hj ht).1.le,(hj ht).2⟩) hr
  · intro t ht
    have hgap := sub_pos.mpr (hu.above t ⟨(hj ht).1.le,(hj ht).2⟩)
    apply ((hu.deriv t (hj ht)).div_const _).congr_deriv
    rw [← sub_div,mass,rho_slow]
    field_simp

theorem Flow.sub (hu : Flow h a b P U) (ha : a ≤ c) (hc : c ≤ e) (hb : e ≤ b) :
    Flow h c e P U :=
  ⟨hu.pos,hc,hu.cont.mono (Icc_subset_Icc ha hb),hu.anti.mono (Icc_subset_Icc ha hb),
    fun t ht => hu.above t (Ioo_subset_Ioo ha hb ht),fun t ht => hu.deriv t (Ioo_subset_Ioo ha hb ht)⟩

theorem Flow.first (hu : Flow h a b P U) {t : ℝ} (ht : t ∈ Icc a b) : U b ≤ U t :=
  hu.anti ht ⟨hu.bound,le_rfl⟩ ht.2

theorem Flow.nonneg (hu : Flow h a b P U) : 0 ≤ U a - U b :=
  sub_nonneg.mpr (hu.first ⟨le_rfl,hu.bound⟩)

theorem Flow.slow (hu : Flow h a b P U) {k : ℝ} (hk : 0 < k)
    (hgap : ∀ t ∈ Ioo a b, k ≤ h*(U t-P t)) :
    U a-U b ≤ (b-a)/k := by
  have hh : U a + a/k ≤ U b + b/k := by
    apply rise hu.bound (hu.cont.add (continuousOn_id.div_const _))
    intro t ht
    refine ⟨_,(hu.deriv t ht).add ((hasDerivAt_id t).div_const k),?_⟩
    rw [neg_div]
    linarith [one_div_le_one_div_of_le hk (hgap t ht)]
  rw [sub_div]
  linarith


theorem Flow.compare (hu : Flow h a b P U) {Q V : ℝ → ℝ}
    (hv : Flow h a b Q V) {δ : ℝ} (hi : U b ≤ V b + δ)
    (hg : ∀ t ∈ Ioo a b, P t ≤ Q t + δ) : U a ≤ V a + δ := by
  apply sub_nonpos.mp
  apply fence hu.bound (hu.cont.sub (hv.cont.add continuousOn_const)) _ (sub_nonpos.mpr hi)
  intro t ht hval
  change 0 < U t - (V t + δ) at hval
  refine ⟨_,(hu.deriv t ht).sub ((hv.deriv t ht).add_const δ),?_⟩
  rw [neg_div,neg_div]
  have hh : h * (V t - Q t) ≤ h * (U t - P t) := by
    apply mul_le_mul_of_nonneg_left _ hu.pos.le
    linarith [hg t ht]
  linarith [one_div_le_one_div_of_le (mul_pos hu.pos (sub_pos.mpr (hv.above t ht))) hh]

theorem Flow.close (hu : Flow h a b P U) {Q V : ℝ → ℝ}
    (hv : Flow h a b Q V) {δ : ℝ} (hi : |U b - V b| ≤ δ)
    (hg : ∀ t ∈ Ioo a b, |P t - Q t| ≤ δ) : |U a - V a| ≤ δ := by
  have hk := abs_le.mp hi
  have hi₁ := hu.compare hv (δ := δ) (by linarith) (fun t ht => by linarith [(abs_le.mp (hg t ht)).2])
  have hi₂ := hv.compare hu (δ := δ) (by linarith) (fun t ht => by linarith [(abs_le.mp (hg t ht)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Flow.integral_tail (hu : Flow h a b P U) {A d K V : ℝ} (hd : 0 < d)
    (hK : 0 < K) (hV : 0 < V)
    (far : ∀ t ∈ Icc a b, d*h*V ≤ |A-t|)
    (gap : ∀ t ∈ Ioo a b, ((A-t)/(d*h))^2 ≤ K*(U t-P t)) :
    U a-U b ≤ 2*K*d/V := by
  have hh := hu.pos
  have hn (t : ℝ) (ht : t ∈ Icc a b) : A-t ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (far t ht))
  let f := fun t => K*d^2*h/(A-t)
  have hf : ContinuousOn f (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) hn
  have he : U a + f a ≤ U b + f b := by
    apply rise hu.bound (hu.cont.add hf)
    intro t ht
    have hne := hn t ⟨ht.1.le,ht.2.le⟩
    have hpos := sub_pos.mpr (hu.above t ht)
    have hs := gap t ht
    rw [div_pow,div_le_iff₀ (by positivity)] at hs
    have hv : HasDerivAt f (K*d^2*h/(A-t)^2) t := by
      apply ((hasDerivAt_const t (K*d^2*h)).div ((hasDerivAt_id t).const_sub A) hne).congr_deriv
      simp
    refine ⟨_,(hu.deriv t ht).add hv,?_⟩
    rw [neg_div,add_comm,←sub_eq_add_neg,sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs]
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : |f t| ≤ K*d/V := by
    dsimp only [f]
    rw [abs_div,abs_of_pos (by positivity : 0 < K*d^2*h),
      div_le_div_iff₀ (abs_pos.mpr (hn t ht)) hV]
    nlinarith only [mul_le_mul_of_nonneg_left (far t ht) (mul_nonneg hK.le hd.le)]
  have ha := (abs_le.mp (hbound a ⟨le_rfl,hu.bound⟩)).1
  have hb := (abs_le.mp (hbound b ⟨hu.bound,le_rfl⟩)).2
  rw [show 2*K*d/V = 2*(K*d/V) by ring]
  linarith


theorem Path.flow {q : ℕ → Param} (hq : Path atTop q (0,0)) {s : ℕ → ℝ}
    (hs : ∀ᶠ i in atTop, 0 < s i) (f : Family) (m : ℕ)
    {B a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < B) :
    ∀ᶠ i in atTop, Flow (q i).1 a b
      (fun t => f.p (q i) t / rho m (q i).1) (fun t => f.hi m B (q i) (s i) t / rho m (q i).1) := by
  filter_upwards [hq.pos,hs] with i hh hs
  have hT : B < Tuning.peak m B (q i) (s i) := lt_add_of_pos_right B (mul_pos (rho_pos m hh) hs)
  exact mkFlow hh (f.up hh (by linarith)) ha hab (hb.trans hT).le

end
end Thirteen.Classic.Tuning
