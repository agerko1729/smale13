module

public import Thirteen.Nest.Drift
public import Thirteen.Nest.Signals

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Polynomial

@[simp] theorem shifted_zero (f : Polynomial ℝ) : shifted f 0 = f := by
  simp [shifted]

theorem shifted_data {f : Polynomial ℝ} {d : ℕ}
    (hm : f.Monic) (hd : f.natDegree = d) (h0 : f.eval 0 = 0) (hn : 1 < d) (p : ℝ) :
    (shifted f p).Monic ∧ (shifted f p).natDegree = d ∧ (shifted f p).eval 0 = 0 := by
  have hl : (C p * X).natDegree < f.natDegree := by
    have := natDegree_mul_le (p := C p) (q := X)
    rw [natDegree_C,natDegree_X] at this
    omega
  refine ⟨?_,?_,?_⟩
  · unfold shifted Monic
    rwa [leadingCoeff_add_of_degree_lt' (degree_lt_degree hl)]
  · unfold shifted
    rw [natDegree_add_eq_left_of_natDegree_lt hl,hd]
  · simp [shifted,h0]

theorem Signals.persist {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) :
    ∃ e : ℝ, 0 < e ∧ ∀ p ∈ Icc 0 e,
      (∀ y ∈ Icc a b, ∃ t z, StrictHit (drifting f p) 0 y (ret f p y) t z) ∧
      Alternates (fun i => ret f p (x i) - x i) := by
  have hit (y : ℝ) (hy : y ∈ Icc a b) :
      ∃ s t z, StrictHit (drifting f 0) 0 y s t z := by
    rw [drifting,shifted_zero]
    exact h.hits y hy
  have near : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ y ∈ Icc a b,
      ∃ t z, StrictHit (drifting f p) 0 y (ret f p y) t z := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨_,_,_,hh⟩ := hit _ hy
    exact (StrictHit.stable (drift_local f) hh).2
  let u := fun i p => ret f p (x i) - x i
  have hc (i : Fin (R+1)) : ContinuousAt (u i) 0 := by
    obtain ⟨_,_,_,hh⟩ := hit _ (h.interval i)
    have hP := (StrictHit.stable (drift_local f) hh).1.continuousAt
    exact (hP.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).sub continuousAt_const
  have sign : ∀ᶠ p in 𝓝 (0 : ℝ), Alternates (fun i => u i p) := by
    apply eventually_all.mpr
    intro i
    have hs : u i.castSucc 0 * u i.succ 0 < 0 := by
      simpa only [u,ret,drifting,shifted_zero] using h.signs i
    exact ((hc _).mul (hc _)).eventually (gt_mem_nhds hs)
  obtain ⟨c,d,ht,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near.and sign)
  obtain ⟨e,he,he'⟩ := exists_between ht.2
  exact ⟨e,he,fun _ hu => hh ⟨ht.1.trans_le hu.1,hu.2.trans_lt he'⟩⟩

end Thirteen.Classic
