module

public import Thirteen.Factory.Transfer
public import Thirteen.Factory.Walk

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning

def changeKnobs (y : Knobs) (p : Param) : Param := (p.1,p.2+y)
def shift (f : Family) (y : Knobs) : Family where
  p q t := f.p (changeKnobs y q) t
  smooth := by
    have h : ContDiff ℝ 2 (fun u : Param × ℝ => (changeKnobs y u.1,u.2)) := by
      unfold changeKnobs
      fun_prop
    exact f.smooth.comp h

variable {f : Family} {y : Knobs} {m : ℕ} {a b A : ℝ}
  {q : ℕ → Param} {s : ℕ → ℝ}

@[simp] theorem shift_p (p : Param) : (shift f y).p (changeKnobs (-y) p) = f.p p := by
  simp [shift,changeKnobs]
@[simp] theorem shift_hi (p : Param) (s : ℝ) :
    (shift f y).hi m 1 (changeKnobs (-y) p) s = f.hi m 1 p s := by
  rw [Family.hi,Family.hi,shift_p]
  rfl
@[simp] theorem shift_p_zero : (shift f y).p (0,0) = f.p (0,y) := by
  simp [shift,changeKnobs]
@[simp] theorem shift_zero : (shift f y).v (0,0) = f.v (0,y) := by simp [Family.v]
@[simp] theorem change_one (y : Knobs) (p : Param) : (changeKnobs y p).1 = p.1 := rfl

theorem recenter (h : Path atTop q y) : Path atTop (fun i => changeKnobs (-y) (q i)) (0,0) := by
  refine ⟨?_,h.pos⟩
  simpa only [changeKnobs,add_neg_cancel,Prod.mk_zero_zero] using
    h.zero.prodMk_nhds (h.knobs.add_const (-y))

theorem initial (ha : 0 ≤ a) (hab : a < 1) (hf : ∀ p, f.p p 1 = 0)
    (hd : f.v (0,y) 1 = 1) (hneg : ∀ t ∈ Ico a 1, f.p (0,y) t < 0)
    (hq : Path atTop q y) {x : ℝ} (hx : 0 < x) (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun i => f.hi m 1 (q i) (s i) a / rho m (q i).1) atTop (𝓝 x) := by
  have h := peak_transfer (m := m) (f := shift f y) ha hab (by norm_num)
    (fun p => hf (changeKnobs y p)) (by simpa only [shift_zero] using hd)
    (by simpa only [shift_p_zero] using hneg) (recenter hq) hx hs
  simpa only [shift_hi,change_one] using h

theorem active (ha : 0 ≤ a) (hA : A ∈ Ioo a b) (hb : b < 1) {g : Letter}
    (hq : Path atTop q y) (hs : ∀ᶠ i in atTop, 0 < s i)
    {x z : ℝ} (hx : 0 < x) (hp : g.Pass x z)
    (hin : Tendsto (fun i => f.hi m 1 (q i) (s i) b / rho m (q i).1) atTop (𝓝 x))
    (hcore : ∀ V ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ v ∈ Icc (-V) V,
      |f.p (q i) (A-g.c*(q i).1*v) / rho m (q i).1 + g.Q.eval v| < ε)
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      f.p (q i) t / rho m (q i).1 ≤ 1 - c*g.Q.eval ((A-t)/(g.c*(q i).1))) :
    Tendsto (fun i => f.hi m 1 (q i) (s i) a / rho m (q i).1) atTop (𝓝 z) := by
  have h := active_transfer (m := m) (f := shift f y) ha hA hb (recenter hq) hs hx hp
    (by simpa only [shift_hi,change_one] using hin)
    (by simpa only [shift_p,change_one] using hcore)
    (by simpa only [shift_p,change_one] using htail)
  simpa only [shift_hi,change_one] using h

theorem inactive (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hq : Path atTop q y) (hs : ∀ᶠ i in atTop, 0 < s i)
    {x : ℝ} (hx : 0 < x)
    (hin : Tendsto (fun i => f.hi m 1 (q i) (s i) b / rho m (q i).1) atTop (𝓝 x))
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      f.p (q i) t / rho m (q i).1 ≤ 1 - c/(q i).1^2) :
    Tendsto (fun i => f.hi m 1 (q i) (s i) a / rho m (q i).1) atTop (𝓝 x) := by
  have h := inactive_transfer (m := m) (f := shift f y) ha hab hb (recenter hq) hs hx
    (by simpa only [shift_hi,change_one] using hin)
    (by simpa only [shift_p,change_one] using htail)
  simpa only [shift_hi,change_one] using h

end Thirteen.Classic.OneEven
