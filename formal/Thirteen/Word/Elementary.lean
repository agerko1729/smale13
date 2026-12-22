module

public import Thirteen.Word.Pair
public import Thirteen.Word.Compression

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter Set
open scoped Topology

def amp (b c : ℝ) : Family := fun h x => -b*(c*h)*Real.exp (b*x)
def logOne (x : ℝ) := Real.log (1+x)
def motion (b c : ℝ) : Family := fun h x => x - logOne (amp b c h x) * b⁻¹

theorem analytic_logOne : AnalyticAt ℝ logOne 0 := by
  unfold logOne
  exact (analyticAt_const.add analyticAt_id).log (by simp)

theorem dslope_logOne : dslope logOne 0 0 = 1 := by
  have he := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by simp)
  rw [dslope_same]
  unfold logOne
  simpa using he.deriv

theorem amp_sym (b c : ℝ) : Sym (amp b c) :=
  ((Sym.const (-b)).mul ((Sym.const c).mul Sym.time)).mul
    (((Sym.const b).mul Sym.label).exp)

@[simp] theorem amp_zero (b c x : ℝ) : amp b c 0 x = 0 := by simp [amp]

theorem amp_near (b c : ℝ) : Near (fun h x => 0 < 1+amp b c h x) := by
  intro x
  exact continuousAt_const.eventually_lt (continuousAt_const.add ((amp_sym b c).cont x))
    (by simp)

theorem motion_sym (b c : ℝ) : Sym (motion b c) :=
  Sym.label.sub (((amp_sym b c).center (amp_zero b c) analytic_logOne).mul
    (Sym.const b⁻¹))

@[simp] theorem motion_zero (b c x : ℝ) : motion b c 0 x = x := by simp [motion, logOne]

theorem motion_level {b c h x : ℝ} (hb : b ≠ 0) (ha : 0 < 1+amp b c h x) :
    Real.exp (-b*motion b c h x) = Real.exp (-b*x) - b*(c*h) := by
  have e : -b*motion b c h x = -b*x + Real.log (1+amp b c h x) := by
    unfold motion logOne
    field_simp
    ring
  rw [e, Real.exp_add, Real.exp_log ha]
  unfold amp
  rw [neg_mul, Real.exp_neg]
  field_simp
  ring

theorem motion_inverse {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    Near (fun h x => motion b (-c) h (motion b c h x) = x) := by
  intro x
  filter_upwards [amp_near b c x, (amp_near b (-c)).comp (motion_sym b c) x]
    with z hz hq
  apply mul_left_cancel₀ (neg_ne_zero.mpr hb)
  apply Real.exp_injective
  rw [motion_level hb hq, motion_level hb hz]
  ring

theorem motion_lead {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    Lead 1 (motion b c) (fun x => c * Real.exp (b*x)) := by
  have hs := (amp_sym b c).center (amp_zero b c) (analytic_dslope analytic_logOne)
  refine ⟨_, ((Sym.const c).mul (((Sym.const b).mul Sym.label).exp)).mul hs, ?_, ?_⟩
  · simp only [amp_zero, dslope_logOne, mul_one]
  · apply Near.of_all
    intro h x
    have ee := slope_factor logOne (amp b c h x)
    rw [show logOne 0 = 0 by simp [logOne], sub_zero] at ee
    unfold motion
    rw [ee]
    unfold amp
    field_simp
    ring

theorem motion_approx {b : ℝ} (hb : b ≠ 0) (c : ℝ) : Approx 3 (motion b c) := by
  refine ⟨fun h => {x | 0 < 1+amp b c h x}, ?_, amp_near b c, ?_, ?_⟩
  · intro h
    apply isOpen_lt continuous_const
    unfold amp
    fun_prop
  · intro h x hx
    change 0 < 1+amp b c h x at hx
    have he : ContinuousAt (fun y => 1+amp b c h y) x := by unfold amp; fun_prop
    exact continuousAt_id.sub ((he.log hx.ne').mul continuousAt_const)
  · intro h n X U hx hu
    have hp (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r →
        ∃ z, Flights (orbitWord b (c*h) r) (X i) z ∧ z ∈ U i :=
      orbit_near hb (motion_level hb (hx i)) (hu i)
    have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i,
        ∃ z, Flights (orbitWord b (c*h) r) (X i) z ∧ z ∈ U i := by
      filter_upwards [self_mem_nhdsWithin, (eventually_all.mpr hp).filter_mono
        nhdsWithin_le_nhds] with r hr he
      exact fun i => he i hr
    obtain ⟨r, he⟩ := hh.exists
    choose Y hY using he
    exact ⟨orbitWord b (c*h) r, le_rfl, Y, hY⟩

theorem builds_const (c : ℝ) : Builds 1 (fun _ => c) := by
  let U := fun (h x : ℝ) => x + h*c
  let V := fun (h x : ℝ) => x + h*(-c)
  have hp : Pair 1 U V :=
    ⟨Sym.label.add (Sym.time.mul (.const _)), Sym.label.add (Sym.time.mul (.const _)),
      by simp [U], by simp [V], Near.of_all (by simp [U, V]),
      Near.of_all (by simp [U, V]), approx_translation _, approx_translation _⟩
  exact ⟨U, V, 1, hp, by decide, ⟨_, .const c, rfl, Near.of_all (by simp [U])⟩⟩

theorem builds_exp (b c : ℝ) : Builds 3 (fun x => c * Real.exp (b*x)) := by
  by_cases hb : b = 0
  · simpa [hb] using (builds_const c).mono (M := 3) (by decide)
  have hp : Pair 3 (motion b c) (motion b (-c)) :=
    ⟨motion_sym _ _, motion_sym _ _, motion_zero _ _, motion_zero _ _,
      motion_inverse hb c, by simpa using motion_inverse hb (-c),
      motion_approx hb c, motion_approx hb (-c)⟩
  exact ⟨_, _, 1, hp, by decide, motion_lead hb c⟩

end Thirteen.Word
