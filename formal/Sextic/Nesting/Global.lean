module

public import Sextic.Nesting.Cover
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Order.Compact

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, Hilbert16/Crossing/Global.lean. -/

/-!
# A global level function

Let K be compact and connected. A continuous real local defining
function on a neighborhood of K gives a global defining function in
a simply connected ambient space. Clip its values at ±δ on a compact
neighborhood, identify the endpoints modulo 2δ and lift to the line.
Connectedness of K ensures the lift takes only one value on K.
-/

open Set Filter Topology
namespace Hilbert16.Crossing

theorem global_level {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {K : Set E}
    (hk : IsCompact K) (hc : IsConnected K) {u : E → ℝ}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContinuousAt u y ∧ (u y = 0 ↔ y ∈ K)) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ K) ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] u := by
  classical
  let V := {y | ContinuousAt u y ∧ (u y = 0 ↔ y ∈ K)}
  obtain ⟨B, hB, hKB, hBV⟩ := exists_compact_between hk isOpen_interior
    (show K ⊆ interior V from fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  have hV : ∀ x ∈ B, ContinuousAt u x ∧ (u x = 0 ↔ x ∈ K) := fun x hx =>
    show x ∈ V from interior_subset (hBV hx)
  have hcont : ContinuousOn u B := fun x hx => (hV x hx).1.continuousWithinAt
  have hFB : frontier B ⊆ B := hB.isClosed.frontier_subset
  have hpos : ∀ x ∈ frontier B, 0 < |u x| := by
    intro x hx
    exact abs_pos.mpr fun he => hx.2 (hKB ((hV x (hFB hx)).2.mp he))
  obtain ⟨d, hd, hδ⟩ := (hB.of_isClosed_subset isClosed_frontier hFB).exists_forall_le'
    (hcont.abs.mono hFB) hpos
  let r := d + d
  have : Fact (0 < r) := ⟨add_pos hd hd⟩
  let q : ℝ → AddCircle r := (↑)
  have hq : Continuous q := AddCircle.continuous_mk' r
  have he : q (-d) = q d := by
    have := AddCircle.coe_add_period r (-d)
    rw [show -d + r = d by dsimp [r]; ring] at this
    exact this.symm
  have hinj : InjOn q (Ico (-d) d) := by
    have hi : -d + r = d := by dsimp [r]; ring
    have hI : Ico (-d) d = Ico (-d) (-d + r) := by rw [hi]
    rw [hI]
    exact fun x hx y hy => (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
  have h0 : (0 : ℝ) ∈ Ico (-d) d := ⟨neg_nonpos.mpr hd.le, hd⟩
  have hne : q d ≠ q 0 := fun hh =>
    (neg_ne_zero.mpr hd.ne') (hinj ⟨le_rfl, by linarith⟩ h0 (he.trans hh))
  let a := fun t : ℝ => max (-d) (min d t)
  have ha : Continuous a := continuous_const.max (continuous_const.min continuous_id)
  have hsmall : ∀ t, |t| < d → a t = t := by
    intro t ht
    exact (congrArg (max (-d)) (min_eq_right (abs_lt.mp ht).2.le)).trans
      (max_eq_right (abs_lt.mp ht).1.le)
  have hlarge : ∀ t, d ≤ |t| → q (a t) = q d := by
    intro t ht
    rcases le_total d t with hh | hh
    · simp [a, min_eq_left hh, max_eq_right (neg_le_self hd.le)]
    · rcases hh.eq_or_lt with rfl | hh
      · simp [a, max_eq_right (neg_le_self hd.le)]
      have hn : t ≤ -d := le_of_not_gt fun hp => (not_lt_of_ge ht) (abs_lt.mpr ⟨hp, hh⟩)
      simpa [a, min_eq_right hh.le, max_eq_left hn] using he
  let F := B.piecewise (fun x => q (a (u x))) (fun _ => q d)
  have hF : Continuous F := by
    refine continuous_piecewise (fun x hx => hlarge _ (hδ x hx)) ?_ continuousOn_const
    rw [hB.isClosed.closure_eq]
    exact (hq.comp ha).comp_continuousOn hcont
  have hiff : ∀ x, F x = q 0 ↔ x ∈ K := by
    intro x
    by_cases hx : x ∈ B
    · rw [show F x = q (a (u x)) from ite_eq_left hx, ← (hV x hx).2]
      by_cases hs : |u x| < d
      · rw [hsmall _ hs]
        exact ⟨hinj (Ioo_subset_Ico_self (abs_lt.mp hs)) h0, congrArg q⟩
      · rw [hlarge _ (le_of_not_gt hs)]
        exact iff_of_false hne (fun he => hs (by simpa [he] using hd))
    · rw [show F x = q d from ite_eq_right hx]
      exact iff_of_false hne (fun hk => hx (interior_subset (hKB hk)))
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨g, ⟨hg, hcomp⟩, _⟩ := (covering r).existsUnique_continuousMap_lifts
    ⟨F, hF⟩ p 0 ((hiff p).mpr hp).symm
  have hqg (x) : q (g x) = F x := congrFun hcomp x
  have hkg : ∀ x ∈ K, g x = 0 := fun x hx =>
    ((covering r).constOn_of_comp hc.isPreconnected g.continuous.continuousOn
      (fun y hy z hz => ((hqg y).trans ((hiff y).mpr hy)).trans
        ((hqg z).trans ((hiff z).mpr hz)).symm) hx hp).trans hg
  refine ⟨g, g.continuous, fun x => ⟨fun he => (hiff x).mp (by rw [← hqg, he]), hkg x⟩, ?_⟩
  intro x hx
  obtain ⟨hu, hz⟩ := hV x (interior_subset (hKB hx))
  have hgu : |g x| < d := by simpa [hkg x hx] using hd
  have huu : |u x| < d := by simpa [hz.mpr hx] using hd
  filter_upwards [mem_interior_iff_mem_nhds.mp (hKB hx),
    g.continuous.continuousAt.abs.eventually_lt continuousAt_const hgu,
    hu.abs.eventually_lt continuousAt_const huu] with y hy hgy huy
  apply hinj (Ioo_subset_Ico_self (abs_lt.mp hgy)) (Ioo_subset_Ico_self (abs_lt.mp huy))
  rw [hqg, show F y = q (a (u y)) from ite_eq_left hy, hsmall _ huy]

end Hilbert16.Crossing
