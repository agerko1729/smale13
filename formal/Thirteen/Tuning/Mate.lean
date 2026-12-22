module

public import Thirteen.Tuning.Endpoints

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

def Mate (f g : Family) (m : ℕ) (b a z : ℝ) (p : Param) (x : ℝ) :=
  Classical.epsilon (fun y => y ∈ Icc a z ∧ g.lo m b p y 0 = f.lo m b p x 0)

structure Matched (f g : Family) (m : ℕ) (b a z : ℝ) (p : Param) : Prop where
  pos : 0 < p.1
  left : f.lo m b p a 0 = g.lo m b p a 0
  right : f.lo m b p z 0 = g.lo m b p z 0

variable {f g : Family} {m : ℕ} {b a z x y : ℝ} {p : Param}

theorem Matched.symm (h : Matched f g m b a z p) : Matched g f m b a z p :=
  ⟨h.pos,h.left.symm,h.right.symm⟩

theorem Matched.mate (h : Matched f g m b a z p) (hb : 0 < b) (ha : 0 ≤ a)
    (hx : x ∈ Icc a z) : Mate f g m b a z p x ∈ Icc a z ∧
      g.lo m b p (Mate f g m b a z p x) 0 = f.lo m b p x 0 := by
  have hm := (f.low_anti (m := m) h.pos hb).antitoneOn
  have hc := (g.low_cont_label (m := m) h.pos hb).mono (show Icc a z ⊆ Ici 0 from
    fun _ hu => ha.trans hu.1)
  have hs : f.lo m b p x 0 ∈ Icc (g.lo m b p z 0) (g.lo m b p a 0) := by
    rw [← h.left,← h.right]
    exact ⟨hm (ha.trans hx.1) ((ha.trans hx.1).trans hx.2) hx.2, hm ha (ha.trans hx.1) hx.1⟩
  exact Classical.epsilon_spec (intermediate_value_Icc' (hx.1.trans hx.2) hc hs)

theorem Matched.mono (h : Matched f g m b a z p) (hb : 0 < b) (ha : 0 ≤ a) :
    StrictMonoOn (Mate f g m b a z p) (Icc a z) := by
  intro x hx y hy hxy
  obtain ⟨hx',hex⟩ := h.mate hb ha hx
  obtain ⟨hy',hey⟩ := h.mate hb ha hy
  by_contra! hv
  have hu := (g.low_anti (m := m) h.pos hb).antitoneOn (ha.trans hy'.1) (ha.trans hx'.1) hv
  have hv' := f.low_anti (m := m) h.pos hb (ha.trans hx.1) (ha.trans hy.1) hxy
  exact (not_le_of_gt hv') (by simpa only [hex,hey] using hu)

variable {I : Type*} {l : Filter I} {q : I → Param} {w : Knobs}

theorem Path.compare (h : Path l q w) (hf : Shape f w b) (hg : Shape g w b)
    (hm : ∀ i, Matched f g m b a z (q i)) (ha : 0 ≤ a)
    (hx : a < x) (hxy : x < y) (hy : y < z) :
    ∀ᶠ i in l, g.lo m b (q i) y 0 < f.lo m b (q i) x 0 := by
  have hu := h.ratio hg m (hx.trans hxy) hy
  have hv := h.ratio hf m hx (hxy.trans hy)
  filter_upwards [hu.eventually_lt hv (sub_lt_sub_left hxy a)] with i hi
  have hs := hm i
  have he : f.separation m b a z (q i) = g.separation m b a z (q i) := by
    simp only [Family.separation,hs.left,hs.right]
  rw [he] at hi
  have hlt : Real.log (g.separation m b y z (q i)) < Real.log (f.separation m b x z (q i)) := by
    exact (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ (slow_pos m hs.pos)).mp hi)
  have hb := zero_lt_one.trans hf.left
  have H := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log (g.sep_pos (m := m) hs.pos hb (ha.trans (hx.trans hxy).le) hy),
      Real.exp_log (f.sep_pos (m := m) hs.pos hb (ha.trans hx.le) (hxy.trans hy))] at H
  unfold Family.separation at H
  linarith [hs.right]

theorem Path.mate (h : Path l q w) (hf : Shape f w b) (hg : Shape g w b)
    (hm : ∀ i, Matched f g m b a z (q i)) (ha : 0 ≤ a) (hx : x ∈ Ioo a z) :
    Tendsto (fun i => Mate f g m b a z (q i) x) l (𝓝 x) := by
  have hb := zero_lt_one.trans hf.left
  have hm' (i : I) := (hm i).mate hb ha ⟨hx.1.le,hx.2.le⟩
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨v,h₁,h₂⟩ := exists_between (max_lt hu hx.1)
    have hv := (le_max_right _ _).trans_lt h₁
    filter_upwards [h.compare hg hf (fun i => (hm i).symm) ha hv h₂ hx.2] with i hi
    obtain ⟨hi',he⟩ := hm' i
    by_contra! hle
    have hc := (g.low_anti (m := m) (hm i).pos hb).antitoneOn (ha.trans hi'.1) (ha.trans hv.le)
      (hle.trans ((le_max_left _ _).trans h₁.le))
    exact (not_le_of_gt hi) (he ▸ hc)
  · intro u hu
    obtain ⟨v,h₁,h₂⟩ := exists_between (lt_min hu hx.2)
    have hv := h₂.trans_le (min_le_right _ _)
    filter_upwards [h.compare hf hg hm ha hx.1 h₁ hv] with i hi
    obtain ⟨hi',he⟩ := hm' i
    by_contra! hle
    have hc := (g.low_anti (m := m) (hm i).pos hb).antitoneOn
      (ha.trans (hx.1.trans h₁).le) (ha.trans hi'.1)
      ((h₂.le.trans (min_le_left _ _)).trans hle)
    exact (not_le_of_gt hi) (he ▸ hc)

end Thirteen.Classic.Tuning
