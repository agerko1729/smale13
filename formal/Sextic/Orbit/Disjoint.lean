module

public import Sextic.Orbit.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Order.Filter.Bases.Finite
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/Disjoint.lean. -/

/-!
# Uniqueness and separation of periodic orbits

Lemma 3.9 (p. 33) uses nonvanishing of the field along a periodic orbit.
Theorem 3.16, Step 2 (p. 38), uses disjoint neighborhoods of any finite collection
of periodic orbits. Both follow from uniqueness for the polynomial ODE.
-/

namespace Hilbert16

open Set Filter
open scoped Topology

private theorem contDiff_eval (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 1 (fun x : Plane => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.eval_C]
      exact contDiff_const
  | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i)

theorem contDiff_velocity (V : Field) : ContDiff ℝ 1 (velocity V) :=
  contDiff_pi.mpr fun i => contDiff_eval (V i)

/-- Two global solutions that agree at one time agree at every time. -/
theorem Solves.eq_of_eq_at {V : Field} {γ σ : ℝ → Plane}
    (hγ : Solves V γ) (hσ : Solves V σ) {t₀ : ℝ} (heq : γ t₀ = σ t₀) : γ = σ := by
  let E := {t | γ t = σ t}
  have hc : IsClosed E :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt)
  have ho : IsOpen E := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    change γ t = σ t at ht
    obtain ⟨K, A, hA, hLip⟩ := (contDiff_velocity V).locallyLipschitz (γ t)
    have hA' : A ∈ 𝓝 (σ t) := ht ▸ hA
    have hγA : ∀ᶠ s in 𝓝 t, γ s ∈ A := (hγ t).continuousAt.preimage_mem_nhds hA
    have hσA : ∀ᶠ s in 𝓝 t, σ s ∈ A := (hσ t).continuousAt.preimage_mem_nhds hA'
    exact ODE_solution_unique_of_eventually (s := fun _ => A) (v := fun _ => velocity V)
      (.of_forall fun _ => hLip) ((Eventually.of_forall hγ).and hγA)
      ((Eventually.of_forall hσ).and hσA) ht
  have hall : E = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨t₀, heq⟩
  exact funext fun t => show t ∈ E from hall.symm ▸ mem_univ t

theorem Solves.translate {V : Field} {γ : ℝ → Plane} (h : Solves V γ) (a : ℝ) :
    Solves V (fun t => γ (t + a)) :=
  fun t => HasDerivAt.comp_add_const t a (h (t + a))

/-- An intersection of two trajectories gives agreement up to a time shift. -/
theorem Solves.eq_translate {V : Field} {γ σ : ℝ → Plane}
    (hγ : Solves V γ) (hσ : Solves V σ) {s t : ℝ} (h : γ s = σ t) :
    (fun r => γ (r + s)) = (fun r => σ (r + t)) :=
  (hγ.translate s).eq_of_eq_at (hσ.translate t) (t₀ := 0) (by simpa using h)

theorem PeriodicOrbit.velocity_ne_zero {V : Field} {C : Set Plane}
    (hC : PeriodicOrbit V C) {x : Plane} (hx : x ∈ C) : velocity V x ≠ 0 := by
  intro hzero
  obtain ⟨γ, hγ, ⟨s, hs⟩, _, rfl⟩ := hC
  obtain ⟨t, ht⟩ := hx
  have hequil : Solves V (fun _ => x) := fun r => hzero.symm ▸ hasDerivAt_const r x
  have heq := hγ.eq_of_eq_at hequil ht
  exact hs (by rw [heq])

theorem PeriodicOrbit.disjoint_of_ne {V : Field} {C D : Set Plane}
    (hC : PeriodicOrbit V C) (hD : PeriodicOrbit V D) (hne : C ≠ D) : Disjoint C D := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := hC
  obtain ⟨σ, hσ, _, _, rfl⟩ := hD
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  have h := hγ.eq_translate hσ (hs.trans ht.symm)
  apply hne
  apply Subset.antisymm
  · rintro _ ⟨r, rfl⟩
    exact ⟨r - s + t, by simpa using (congrFun h (r - s)).symm⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨r - t + s, by simpa using congrFun h (r - t)⟩

/-- All neighborhoods may be taken within the specified open square (or any open set). -/
theorem disjoint_neighborhoods {V : Field} {K : Set Plane} (hK : IsOpen K)
    (S : Finset (Set Plane)) (hS : ∀ C ∈ S, PeriodicOrbit V C ∧ C ⊆ K) :
    ∃ U : ↥S → Set Plane, (∀ C, IsOpen (U C) ∧ C.val ⊆ U C ∧ U C ⊆ K) ∧
      Pairwise (fun C D => Disjoint (U C) (U D)) := by
  have ho (C : ↥S) : PeriodicOrbit V C.val := (hS C.val C.property).1
  have hsep : Pairwise (fun C D : ↥S => Disjoint (𝓝ˢ C.val) (𝓝ˢ D.val)) := by
    intro C D hne
    have hd := (ho C).disjoint_of_ne (ho D) (fun h => hne (Subtype.ext h))
    have h := SeparatedNhds.of_isCompact_isCompact (ho C).isCompact (ho D).isCompact hd
    exact h.disjoint_nhdsSet
  obtain ⟨U, hU, hd⟩ := hsep.exists_mem_filter_basis_of_disjoint
    (fun C : ↥S => hasBasis_nhdsSet C.val)
  refine ⟨fun C => U C ∩ K, ?_, ?_⟩
  · intro C
    exact ⟨(hU C).1.inter hK, subset_inter (hU C).2 (hS C.val C.property).2, inter_subset_right⟩
  · exact fun _ _ hne => (hd hne).mono inter_subset_left inter_subset_left

end Hilbert16
