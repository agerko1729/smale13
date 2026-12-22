module

public import Thirteen.Tuning.Model

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

structure Path {I : Type*} (l : Filter I) (q : I → Param) (y : Knobs) : Prop where
  lim : Tendsto q l (𝓝 (0,y))
  pos : ∀ᶠ i in l, 0 < (q i).1

def peak (m : ℕ) (b : ℝ) (q : Param) (s : ℝ) := b+rho m q.1*s
def Family.lo (f : Family) (m : ℕ) (b : ℝ) (q : Param) (s : ℝ) :=
  lower (mass m q.1) (peak m b q s) (f.p q)
def Family.hi (f : Family) (m : ℕ) (b : ℝ) (q : Param) (s : ℝ) :=
  upper (mass m q.1) (peak m b q s) (f.p q)

variable {I : Type*} {l : Filter I} {q : I → Param} {y : Knobs} {m : ℕ} {b : ℝ}

theorem peak_pos {p : Param} {s : ℝ} (hh : 0 < p.1) (hb : 0 < b) (hs : 0 ≤ s) :
    0 < peak m b p s := add_pos_of_pos_of_nonneg hb (mul_nonneg (rho_pos m hh).le hs)

theorem peak_mono {p : Param} (hh : 0 < p.1) : StrictMono (peak m b p) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (rho_pos m hh)) b

theorem Path.zero (h : Path l q y) : Tendsto (fun i => (q i).1) l (𝓝 0) :=
  continuous_fst.continuousAt.tendsto.comp h.lim

theorem Path.knobs (h : Path l q y) : Tendsto (fun i => (q i).2) l (𝓝 y) :=
  continuous_snd.continuousAt.tendsto.comp h.lim

theorem Path.peak (h : Path l q y) (m : ℕ) (b s : ℝ) :
    Tendsto (fun i => peak m b (q i) s) l (𝓝 b) := by
  simpa [Tuning.peak] using ((rho_lim m h.zero).mul_const s).const_add b

theorem Path.close (h : Path l q y) {g : Param → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ t ∈ Icc 0 2, |g (q i) t-g (0,y) t| < e :=
  h.lim.eventually (close_uniform hc 0 2 (0,y) he)

theorem Path.bounded (h : Path l q y) {g : Param → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ i in l, ∀ t ∈ Icc 0 2, |g (q i) t| ≤ K-1 := by
  have hv : Continuous (fun t : ℝ => |g (0,y) t|) :=
    (hc.comp (continuous_const.prodMk continuous_id)).abs
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image hv.continuousOn
  refine ⟨|A|+2,by linarith [abs_nonneg A],?_⟩
  filter_upwards [h.close hc zero_lt_one] with i hi t ht
  have ht' : |g (0,y) t| ≤ A := hA ⟨t,ht,rfl⟩
  linarith [hi t ht,abs_sub_abs_le_abs_sub (g (q i) t) (g (0,y) t),le_abs_self A]

theorem Path.eval (h : Path l q y) {g : Param → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) {u : I → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun i => g (q i) (u i)) l (𝓝 (g (0,y) a)) :=
  hc.continuousAt.tendsto.comp (h.lim.prodMk_nhds hu)

theorem Path.band (h : Path l q y) {g : Param → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) {e : ℝ} (he : 0 < e)
    {u v : I → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a)) :
    ∀ᶠ i in l, ∀ t ∈ Icc (u i) (v i), |g (q i) t-g (0,y) a| < e := by
  have H : ∀ᶠ z : Param × ℝ in 𝓝 ((0,y),a), |g z.1 z.2-g (0,y) a| < e :=
    (hc.continuousAt.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp [he])
  obtain ⟨δ,hδ,H'⟩ := Metric.eventually_nhds_iff.mp H
  filter_upwards [Metric.tendsto_nhds.mp h.lim δ hδ,Metric.tendsto_nhds.mp hu δ hδ,
    Metric.tendsto_nhds.mp hv δ hδ] with i hi hᵤ hᵥ t ht
  apply H' (y := (q i,t))
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨hi,?_⟩
  rw [Real.dist_eq,abs_lt] at hᵤ hᵥ ⊢
  constructor <;> linarith [ht.1,ht.2]

/-- The limiting profile has its minimum at one, and unit slope at the peak. -/
structure Shape (f : Family) (y : Knobs) (b : ℝ) : Prop where
  left : 1 < b
  right : b < 2
  depth : f.p (0,y) 1 < f.p (0,y) 0
  min : ∀ t ∈ Icc 0 1, f.p (0,y) 1 ≤ f.p (0,y) t
  mono : MonotoneOn (f.p (0,y)) (Icc 1 2)
  slope : f.v (0,y) b = 1

theorem Family.low {p : Param} {s : ℝ} (f : Family) (hh : 0 < p.1)
    (ht : 0 < peak m b p s) : Lower (mass m p.1) (peak m b p s) (f.p p) (f.lo m b p s) :=
  Tuning.low (f.pc p) (mass_pos m hh) ht

theorem Family.up {p : Param} {s : ℝ} (f : Family) (hh : 0 < p.1)
    (ht : 0 < peak m b p s) : Upper (mass m p.1) (peak m b p s) (f.p p) (f.hi m b p s) :=
  Tuning.up (f.pc p) (mass_pos m hh) ht

end Thirteen.Classic.Tuning
