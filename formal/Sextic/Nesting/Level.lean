module

public import Sextic.Nesting.Nearest
public import Sextic.Nesting.Global

@[expose] public section

/- Adapted from A. Gerko, TwoNests Lean project, Hilbert16/Crossing/Level.lean. -/

/-! A defining equation for the entire orbit, with coorientation given by the field. -/

open Set Filter Topology
noncomputable section
namespace Hilbert16
namespace Crossing

variable {V : Field} {C : Set Plane} (hc : PeriodicOrbit V C)

def signed (x : Plane) := det₂ (velocity V (near hc x)) (x - near hc x)

lemma signed_zero (x : Plane) : signed hc x = 0 ↔ x ∈ C := by
  constructor
  · intro h
    let v := velocity V (near hc x)
    let w := x - near hc x
    have he : sq v * sq w = det₂ v w ^ 2 + dot v w ^ 2 := by
      unfold sq dot det₂
      ring
    have hv : 0 < sq v := sq_pos (hc.velocity_ne_zero (near_mem hc x))
    have hw : w = 0 := by
      by_contra hn
      have hpos := mul_pos hv (sq_pos hn)
      rw [he, show det₂ v w = 0 from h, show dot v w = 0 from normal hc x] at hpos
      norm_num at hpos
    exact (sub_eq_zero.mp hw).symm ▸ near_mem hc x
  · intro hx
    simp [signed, near_eq hc hx, det₂]

lemma signed_derivative {p : Plane} (hp : p ∈ C) :
    AnalyticAt ℝ (signed hc) p ∧
      ∀ w, fderiv ℝ (signed hc) p w = det₂ (velocity V p) w := by
  obtain ⟨γ, τ, hγ, hτ, he, hnear⟩ := chart hc hp
  let a := deriv γ ∘ τ
  let b := fun z => z - γ (τ z)
  have ha : AnalyticAt ℝ a p := (hγ.analyticAt (τ p)).deriv.comp hτ
  have hb : AnalyticAt ℝ b p := analyticAt_id.sub ((hγ.analyticAt (τ p)).comp hτ)
  let k := fun z => det₂ (a z) (b z)
  have hk : AnalyticAt ℝ k p :=
    ((analyticAt_pi_iff.mp ha 0).mul (analyticAt_pi_iff.mp hb 1)).sub
      ((analyticAt_pi_iff.mp ha 1).mul (analyticAt_pi_iff.mp hb 0))
  have hkg : signed hc =ᶠ[𝓝 p] k := by
    filter_upwards [hnear] with x hx
    simp only [signed, hx, Function.comp_apply, k, a, b, (hγ (τ x)).deriv]
  refine ⟨hk.congr hkg.symm, fun w => ?_⟩
  rw [hkg.fderiv_eq]
  let L := fun s : ℝ => p + s • w
  have hL0 : L 0 = p := by simp [L]
  have hL : HasDerivAt L w 0 := by
    simpa only [L, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have hA := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hτL := hτ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hB := hL.sub ((hγ (τ (L 0))).scomp 0 hτL)
  have hK := hk.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have h₁ := hasDerivAt_pi.mp hA
  have h₂ := hasDerivAt_pi.mp hB
  rw [hK.unique (((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0)))]
  simp [a, b, hL0, (hγ (τ p)).deriv, he, det₂]
  ring

end Crossing

/-- The level function is continuous on the whole plane and analytic
near the orbit. Its oriented differential is exactly the determinant
with the velocity vector. -/
theorem PeriodicOrbit.global_equation {V : Field} {C : Set Plane} (hc : PeriodicOrbit V C) :
    ∃ g : Plane → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ C) ∧
      ∀ p ∈ C, AnalyticAt ℝ g p ∧ ∀ w, fderiv ℝ g p w = det₂ (velocity V p) w := by
  have hconn : IsConnected C := by
    obtain ⟨γ, hγ, _, _, rfl⟩ := hc
    exact isConnected_range (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)
  obtain ⟨g, hg, hz, he⟩ := Crossing.global_level hc.isCompact hconn
    (u := Crossing.signed hc) fun x hx =>
      (Crossing.signed_derivative hc hx).1.eventually_analyticAt.mono
        fun y hy => ⟨hy.continuousAt, Crossing.signed_zero hc y⟩
  refine ⟨g, hg, hz, fun x hx => ?_⟩
  obtain ⟨ha, hd⟩ := Crossing.signed_derivative hc hx
  exact ⟨ha.congr (he x hx).symm, by rwa [(he x hx).fderiv_eq]⟩

end Hilbert16
