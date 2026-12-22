module

public import Sextic.PassageAction

@[expose] public section

/-!
# Compact coefficient ranges

The time-dependent coefficients of a rational field can be parameterized
by a continuous map into a compact set. Checking denominators on this
set at the entering state suffices for smooth substitution on trajectories.
-/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

namespace Family

variable {T C : Type*} [TopologicalSpace T] [TopologicalSpace C]

structure Coeffs (T C : Type*) [TopologicalSpace T] [TopologicalSpace C] where
  domain : Set C
  compact : IsCompact domain
  atTime : T → C
  cont : Continuous atTime
  mem : ∀ t, atTime t ∈ domain

structure Regular (L : Coeffs T C) (F : C → ℝ → ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn (fun c => F c a) L.domain
  acts : Acts (fun t x => F (L.atTime t) x) a

variable (L : Coeffs T C)

theorem Coeffs.bounded_action {f : C → ℝ} (hf : ContinuousOn f L.domain) :
    ∃ g : T →ᵇ ℝ, ∀ t, g t = f (L.atTime t) := by
  have hc : Continuous (f ∘ L.atTime) :=
    continuousOn_univ.mp (hf.comp L.cont.continuousOn (fun t _ => L.mem t))
  obtain ⟨M, hM⟩ := L.compact.bddAbove_image hf.norm
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc M
    (fun t => hM ⟨_, L.mem t, rfl⟩), fun _ => rfl⟩

namespace Regular

variable {L} {a : ℝ} {F H : C → ℝ → ℝ}

theorem time {f : C → ℝ} (hf : ContinuousOn f L.domain) :
    Regular L (fun c _ => f c) a := by
  obtain ⟨g,hg⟩ := L.bounded_action hf
  exact ⟨hf, ⟨fun _ => g, contDiffAt_const, Eventually.of_forall fun _ => hg⟩⟩

theorem scalar (c : ℝ) : Regular L (fun _ _ => c) a :=
  ⟨continuousOn_const, Acts.scalar c⟩

theorem state : Regular L (fun _ x => x) a := ⟨continuousOn_const, Acts.state⟩

theorem add (hF : Regular L F a) (hH : Regular L H a) :
    Regular L (fun c x => F c x + H c x) a := ⟨hF.cont.add hH.cont, hF.acts.add hH.acts⟩

theorem sub (hF : Regular L F a) (hH : Regular L H a) :
    Regular L (fun c x => F c x - H c x) a := ⟨hF.cont.sub hH.cont, hF.acts.sub hH.acts⟩

theorem mul (hF : Regular L F a) (hH : Regular L H a) :
    Regular L (fun c x => F c x * H c x) a := ⟨hF.cont.mul hH.cont, hF.acts.mul hH.acts⟩

theorem neg (hF : Regular L F a) : Regular L (fun c x => -F c x) a := by
  simpa only [neg_one_mul] using (scalar (-1)).mul hF

theorem pow (hF : Regular L F a) (n : ℕ) : Regular L (fun c x => F c x ^ n) a :=
  ⟨hF.cont.pow n, hF.acts.pow n⟩

theorem poly (hF : Regular L F a) (P : Polynomial ℝ) :
    Regular L (fun c x => P.eval (F c x)) a :=
  ⟨P.continuous.comp_continuousOn hF.cont, hF.acts.poly P⟩

theorem lower (hF : Regular L F a) (h : ∀ c ∈ L.domain, F c a ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ L.domain, δ ≤ |F c a| :=
  L.compact.exists_forall_le' hF.cont.abs (fun c hc => abs_pos.mpr (h c hc))

theorem div (hF : Regular L F a) (hH : Regular L H a)
    (h : ∀ c ∈ L.domain, H c a ≠ 0) :
    Regular L (fun c x => F c x / H c x) a := by
  obtain ⟨δ, hd, hd'⟩ := hH.lower h
  exact ⟨hF.cont.div hH.cont h, hF.acts.div_lower hH.acts hd (fun t => hd' _ (L.mem t))⟩

/-- Strict signs persist on a common sup-norm neighborhood of the entering state. -/
theorem positive (hF : Regular L F a) (h : ∀ c ∈ L.domain, 0 < F c a) :
    ∀ᶠ f : T →ᵇ ℝ in 𝓝 (flat T a), ∀ t, 0 < F (L.atTime t) (f t) := by
  obtain ⟨δ, hd, hd'⟩ := L.compact.exists_forall_le' hF.cont h
  obtain ⟨G, hg, he⟩ := hF.acts
  have hh : ∀ᶠ f in 𝓝 (flat T a), ‖G f - G (flat T a)‖ < δ := by
    have hz := (hg.continuousAt.tendsto.sub_const (G (flat T a))).norm
    rw [sub_self, norm_zero] at hz
    exact hz.eventually (eventually_lt_nhds hd)
  filter_upwards [he, hh] with f hf hnorm t
  have hv := ((G f - G (flat T a)).norm_coe_le_norm t).trans_lt hnorm
  change |G f t - G (flat T a) t| < δ at hv
  rw [hf, he.self_of_nhds, flat_apply] at hv
  linarith [(abs_lt.mp hv).1, hd' _ (L.mem t)]

end Regular

end Family

end Sextic.Passage
