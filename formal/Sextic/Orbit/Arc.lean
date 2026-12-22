module

public import Sextic.Orbit.Disjoint
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/Arc.lean. -/

/-!
# One traversal and periodic extension

Lemma 3.9 (pp. 33–34) takes a least period of a periodic orbit and uses a
return to the initial point to produce a periodic orbit of the rotated field.
Here we justify both operations for the global solutions used in Theorem A.
-/

namespace Hilbert16

open Set Function Filter
open scoped Topology

/-- A repeated value of a solution gives a period. -/
theorem Solves.periodic_of_eq {V : Field} {γ : ℝ → Plane} (h : Solves V γ)
    {s t : ℝ} (heq : γ s = γ t) : Periodic γ (s - t) := by
  intro r
  have hs := congrFun (h.eq_translate h heq) (r - t)
  simpa only [sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] using hs

/-- A nonconstant periodic solution has a least positive period and traces its
orbit without repeating any point on the half-open interval of that length. -/
theorem Solves.exists_least_period {V : Field} {γ : ℝ → Plane} (h : Solves V γ)
    (hnc : ∃ t, γ t ≠ γ 0) (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) :
    ∃ T : ℝ, IsLeast {s | 0 < s ∧ Periodic γ s} T ∧ InjOn γ (Ico 0 T) := by
  have horb : PeriodicOrbit V (range γ) := ⟨γ, h, hnc, hp, rfl⟩
  have hne : ∀ᶠ t in 𝓝[≠] 0, γ t ≠ γ 0 :=
    (h 0).eventually_ne (horb.velocity_ne_zero (mem_range_self 0))
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hne)
  have hlower {t : ℝ} (ht : 0 < t) (hret : γ t = γ 0) : δ ≤ t := by
    by_contra! hlt
    exact hnear (by simpa [abs_of_pos ht] using hlt) ht.ne' hret
  obtain ⟨P, hP, hper⟩ := hp
  have hret : γ P = γ 0 := by simpa using hper 0
  have hc : IsClosed {s | γ s = γ 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt) continuous_const
  have hcompact : IsCompact (Icc δ P ∩ {s | γ s = γ 0}) := isCompact_Icc.inter_right hc
  obtain ⟨T, ⟨⟨hδT, hTP⟩, hTret⟩, hmin⟩ :=
    hcompact.exists_isLeast ⟨P, ⟨hlower hP hret, le_rfl⟩, hret⟩
  have hleast : IsLeast {s | 0 < s ∧ Periodic γ s} T := by
    refine ⟨⟨hδ.trans_le hδT, by simpa using h.periodic_of_eq hTret⟩, ?_⟩
    rintro s ⟨hs, hsp⟩
    rcases le_total P s with hPs | hsP
    · exact hTP.trans hPs
    · have hsret : γ s = γ 0 := by simpa using hsp 0
      exact hmin ⟨⟨hlower hs hsret, hsP⟩, hsret⟩
  refine ⟨T, hleast, ?_⟩
  have hle {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
      (heq : γ s = γ t) : s ≤ t := by
    by_contra! hlt
    have hTs : T ≤ s - t := hleast.2 ⟨sub_pos.mpr hlt, h.periodic_of_eq heq⟩
    exact (not_le_of_gt hs.2) (hTs.trans (sub_le_self s ht.1))
  exact fun s hs t ht heq => le_antisymm (hle hs ht heq) (hle ht hs heq.symm)

/-- A solution arc returning at time `T` extends to a solution on all of ℝ.
At the seam, both of its one-sided derivatives are the velocity at the starting point. -/
theorem exists_periodic_extension {V : Field} {γ : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (velocity V (γ t)) t) (hret : γ T = γ 0) :
    ∃ σ, Solves V σ ∧ Periodic σ T ∧ EqOn σ γ (Icc 0 T) := by
  let σ : ℝ → Plane := fun t => γ (toIcoMod hT 0 t)
  have hp : Periodic σ T := fun t => congrArg γ (toIcoMod_add_right hT 0 t)
  have heq : EqOn σ γ (Icc 0 T) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · simpa [σ, hret] using hp 0
    · exact congrArg γ ((toIcoMod_eq_self hT).mpr ⟨ht.1, by simpa using hlt⟩)
  have hzero : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hclosed (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt σ (velocity V (σ t)) (Icc 0 T) t := by
    rw [heq ht]
    exact (hγ t ht).hasDerivWithinAt.congr_of_mem heq ht
  have hleft : HasDerivWithinAt σ (velocity V (σ 0)) (Icc (-T) 0) 0 := by
    have hγT : HasDerivAt γ (velocity V (σ 0)) (0 + T) := by
      rw [zero_add, heq hzero, ← hret]
      exact hγ T ⟨hT.le, le_rfl⟩
    refine (HasDerivAt.comp_add_const 0 T hγT).hasDerivWithinAt.congr_of_mem ?_
      ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    rintro t ⟨ht, ht'⟩
    exact (hp t).symm.trans (heq ⟨by linarith, by linarith⟩)
  have hlocal (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivAt σ (velocity V (σ t)) t := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · apply (hleft.union (hclosed 0 hzero)).hasDerivAt
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le]
      exact Icc_mem_nhds (neg_neg_of_pos hT) hT
    · exact (hclosed t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht' ht.2)
  refine ⟨σ, ?_, hp, heq⟩
  intro t
  let k := toIcoDiv hT 0 t
  have hshift (s : ℝ) : σ (s - k • T) = σ s := congrArg γ (toIcoMod_sub_zsmul hT 0 s k)
  have hloc := hlocal (t - k • T) (toIcoMod_mem_Ico' hT t)
  rw [hshift] at hloc
  exact (HasDerivAt.comp_sub_const t (k • T) hloc).congr_of_eventuallyEq
    (.of_forall fun s => (hshift s).symm)

/-- The image of a closed, nonstationary solution arc is a periodic orbit. -/
theorem periodicOrbit_of_arc {V : Field} {γ : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (velocity V (γ t)) t)
    (hret : γ T = γ 0) (hnz : velocity V (γ 0) ≠ 0) : PeriodicOrbit V (γ '' Icc 0 T) := by
  obtain ⟨σ, hσ, hp, heq⟩ := exists_periodic_extension hT hγ hret
  refine ⟨σ, hσ, ?_, ⟨T, hT, hp⟩, ?_⟩
  · by_contra! hc
    have hconst : HasDerivAt σ 0 0 :=
      (hasDerivAt_const (0 : ℝ) (σ 0)).congr_of_eventuallyEq (.of_forall hc)
    have hz := (hσ 0).unique hconst
    rw [heq ⟨le_rfl, hT.le⟩] at hz
    exact hnz hz
  · rw [← hp.image_Icc hT 0, zero_add]
    exact image_congr heq

end Hilbert16
