module

public import Thirteen.Tuning.Action
public import Thirteen.Tuning.Ratio

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

namespace Family
variable (f : Family) {p : Param} {h b s : ℝ} {m : ℕ}

theorem low_anti (hh : 0 < p.1) (hb : 0 < b) :
    StrictAntiOn (fun s => f.lo m b p s 0) (Ici 0) := by
  intro x hx y _ h
  have h₁ := peak_pos (m := m) hh hb hx
  have h₂ := peak_mono (m := m) (b := b) hh h
  exact (f.low hh h₁).peaks (f.low hh (h₁.trans h₂)) (mass_pos m hh)
    (f.pc _).continuous.continuousOn h₂ ⟨le_rfl,h₁.le⟩

theorem high_mono (hh : 0 < p.1) (hb : 0 < b) :
    StrictMonoOn (fun s => f.hi m b p s 0) (Ici 0) := by
  intro x hx y _ h
  have h₁ := peak_pos (m := m) hh hb hx
  have h₂ := peak_mono (m := m) (b := b) hh h
  exact neg_lt_neg_iff.mp ((f.up hh h₁).neg.peaks (f.up hh (h₁.trans h₂)).neg (mass_pos m hh)
    (f.pc _).continuous.neg.continuousOn h₂ ⟨le_rfl,h₁.le⟩)

theorem sep_pos (hh : 0 < p.1) (hb : 0 < b) {x z : ℝ} (hx : 0 ≤ x) (hz : x < z) :
    0 < f.separation m b x z p := sub_pos.mpr (f.low_anti hh hb hx (hx.trans hz.le) hz)

theorem low_cont_knobs (hh : 0 < h) (hb : 0 < b) (hs : 0 ≤ s) :
    Continuous (fun y => f.lo m b (h,y) s 0) := by
  have hc : Continuous (Function.uncurry fun y t => f.p (h,y) t) :=
    f.smooth.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro y
  exact low_cont (mass_pos m hh) hc (T := fun y => peak m b (h,y) s) (by unfold peak rho; fun_prop)
    (fun y hy => f.low (p := (h,y)) hh hy) (peak_pos (p := (h,y)) hh hb hs)

theorem low_cont_label (hh : 0 < p.1) (hb : 0 < b) :
    ContinuousOn (fun s => f.lo m b p s 0) (Ici 0) := by
  have hc : Continuous (Function.uncurry fun (_ : ℝ) t => f.p p t) :=
    (f.pc p).continuous.comp continuous_snd
  have ht : Continuous (peak m b p) := by unfold peak; fun_prop
  intro x hx
  exact (low_cont (mass_pos m hh) hc ht (fun _ => f.low hh)
    (peak_pos hh hb hx)).continuousWithinAt

theorem high_cont_label (hh : 0 < p.1) (hb : 0 < b) :
    ContinuousOn (fun s => f.hi m b p s 0) (Ici 0) := by
  have hc : Continuous (Function.uncurry fun (_ : ℝ) t => -f.p p t) :=
    (f.pc p).continuous.neg.comp continuous_snd
  have ht : Continuous (peak m b p) := by unfold peak; fun_prop
  intro x hx
  have H := (low_cont (mass_pos m hh) hc ht (fun _ hT => (f.up hh hT).neg)
    (peak_pos hh hb hx)).neg
  simpa [Pi.neg_def] using H.continuousWithinAt (s := Ici 0)

end Family

namespace Factory
variable {D m : ℕ} {u v : List Letter} (F : Factory D m u v)

theorem zero_square : (0,0) ∈ Knobs.square F.δ := by
  have h : (0:ℝ) ∈ Icc (-F.δ) F.δ := ⟨neg_nonpos.mpr F.δpos.le,F.δpos.le⟩
  exact ⟨h,h⟩
theorem b_pos : 0 < F.b := zero_lt_one.trans (F.shape₁ _ F.zero_square).left

def first (z : ℝ) (p : Param) :=
  F.plus.lo m F.b p z 0 - F.minus.lo m F.b p z 0
def second (a z : ℝ) (p : Param) :=
  mass m p.1 * Real.log (F.minus.separation m F.b a z p) -
    mass m p.1 * Real.log (F.plus.separation m F.b a z p)

theorem first_cont {h z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) :
    Continuous (fun y => F.first z (h,y)) :=
  (F.plus.low_cont_knobs hh F.b_pos hz).sub (F.minus.low_cont_knobs hh F.b_pos hz)

theorem second_cont {h a z : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hz : a < z) :
    Continuous (fun y => F.second a z (h,y)) := by
  have hf (f : Family) : Continuous (fun y => mass m h * Real.log (f.separation m F.b a z (h,y))) :=
    continuous_const.mul
      (((f.low_cont_knobs hh F.b_pos ha).sub (f.low_cont_knobs hh F.b_pos (ha.trans hz.le))).log
        (fun y => (f.sep_pos (p := (h,y)) hh F.b_pos ha hz).ne'))
  exact (hf _).sub (hf _)

theorem first_mono {h z : ℝ} (hh : 0 < h) (hz : 0 < z) (hδ : rho m h*z ≤ F.δ) (r : ℝ) :
    StrictMono (fun x => F.first z (h,(x,r))) := by
  intro x y hxy
  let X := (h,(x,r))
  let Y := (h,(y,r))
  let T := F.b+rho m h*z
  have ht : T ∈ Ioc F.b (F.b+F.δ) :=
    ⟨lt_add_of_pos_right _ (mul_pos (rho_pos m hh) hz),add_le_add_right hδ _⟩
  have hT : 0 < T := F.b_pos.trans ht.1
  have hx (f : Family) : Lower (mass m h) T (f.p X) (f.lo m F.b X z) := f.low (p := X) hh hT
  have hy (f : Family) : Lower (mass m h) T (f.p Y) (f.lo m F.b Y z) := f.low (p := Y) hh hT
  have hp := F.tilt h hh x y hxy r
  have h₁ := (hx F.plus).strictOrder (hy F.plus) (mass_pos m hh)
    (F.plus.pc _).continuous.continuousOn (F.plus.pc _).continuous.continuousOn
    le_rfl hT.le le_rfl le_rfl (fun t h' => (hp t ⟨h'.1.le,h'.2.le.trans ht.2⟩).1)
    (by rw [(hx F.plus).peak,(hy F.plus).peak]; exact F.tilt' h hh x y hxy r T ht)
  have h₂ := (hy F.minus).order (hx F.minus) (mass_pos m hh)
    le_rfl hT.le le_rfl le_rfl (fun t h' => (hp t ⟨h'.1.le,h'.2.le.trans ht.2⟩).2)
    (by rw [(hy F.minus).peak,(hx F.minus).peak]; exact (hp T ⟨hT.le,ht.2⟩).2)
  exact (sub_lt_sub_right h₁ _).trans_le (sub_le_sub_left h₂ _)

end Factory
end Thirteen.Classic.Tuning
