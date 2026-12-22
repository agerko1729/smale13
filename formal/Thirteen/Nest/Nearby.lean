module

public import Thirteen.Nest.Upgrade
public import Thirteen.Nest.Tilts

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

theorem RegularSignals.nearby {f : Polynomial ℝ} {R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : RegularSignals f a b x) (j : ℕ) :
    ∀ᶠ p in 𝓝 (0 : ℝ), RegularSignals (tiltAt f j p) a b x := by
  have hit (y : ℝ) (hy : y ∈ Icc a b) :
      ∃ s t z, StrictHit (tilting f j 0) 0 y s t z := by
    rw [tilting,tiltAt_zero]
    exact h.hits y hy
  have near : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ y ∈ Icc a b,
      ∃ t z, StrictHit (tilting f j p) 0 y (tiltedRet f j p y) t z := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨_,_,_,hh⟩ := hit _ hy
    exact (StrictHit.stable (tilt_local f j) hh).2
  let u := fun i p => tiltedRet f j p (x i) - x i
  have hc (i : Fin (R+1)) : ContinuousAt (u i) 0 := by
    obtain ⟨_,_,_,hh⟩ := hit _ (h.interval i)
    have hP := (StrictHit.stable (tilt_local f j) hh).1.continuousAt
    exact (hP.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).sub continuousAt_const
  have sign : ∀ᶠ p in 𝓝 (0 : ℝ), Alternates (fun i => u i p) := by
    apply eventually_all.mpr
    intro i
    have hs : u i.castSucc 0 * u i.succ 0 < 0 := by
      simpa only [u,tiltedRet,tilting,tiltAt_zero] using h.signs i
    exact ((hc _).mul (hc _)).eventually (gt_mem_nhds hs)
  let P := tiltedRet f j
  have h0 : P 0 = returnMap (classicalField f) 0 := by
    funext t
    simp only [P,tiltedRet,tilting,tiltAt_zero]
  have reg : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ y ∈ Icc a b,
      0 < deriv (P p) y ∧ (P p y = y → deriv (P p) y ≠ 1) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨_,_,_,hh⟩ := hit _ hy
    have hcP : ContDiffAt ℝ ⊤ (Function.uncurry P) (0,y) :=
      (StrictHit.stable (tilt_local f j) hh).1
    have hv : ContinuousAt (fun u : ℝ × ℝ => deriv (P u.1) u.2) (0,y) :=
      (vertical_contDiffAt hcP).continuousAt
    have hs : 0 < deriv (P 0) y := by rw [h0]; exact h.slope y hy
    refine (hv.eventually (lt_mem_nhds hs)).and ?_
    by_cases he : P 0 y = y
    · have he' : deriv (P 0) y ≠ 1 := by
        rw [h0] at he ⊢
        exact h.simple y hy he
      filter_upwards [hv.eventually_ne he'] with u hu _
      exact hu
    · have hD : ContinuousAt (fun u : ℝ × ℝ => P u.1 u.2 - u.2) (0,y) :=
        hcP.continuousAt.sub continuousAt_snd
      filter_upwards [hD.eventually_ne (sub_ne_zero.mpr he)] with u hu heq
      exact (hu (sub_eq_zero.mpr heq)).elim
  filter_upwards [near,sign,reg] with p hp hs hr
  have hmono : MonotoneOn (P p) (Icc a b) := by
    have hc' (y : ℝ) (hy : y ∈ Icc a b) : AnalyticAt ℝ (P p) y := by
      obtain ⟨t,z,hh⟩ := hp y hy
      exact analyticReturn hh
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hc' y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hc' y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => (hr y (interior_subset hy)).1.le)
  exact ⟨⟨fun y hy => ⟨_,hp y hy⟩,hmono,h.ordered,h.interval,hs⟩,
    fun y hy => (hr y hy).1,fun y hy => (hr y hy).2⟩

end Thirteen.Classic
