module

public import Sextic.PassageFlow
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! Pointwise rational operations on bounded continuous trajectories. -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Sextic.Passage

namespace Family

variable {D : Type*} [TopologicalSpace D]

def flat (D : Type*) [TopologicalSpace D] : ℝ →L[ℝ] (D →ᵇ ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

@[simp] theorem flat_apply (a : ℝ) (d : D) : flat D a d = a := by
  change a * 1 = a
  rw [mul_one]


/-- Smooth action on the sup-norm space near the constant state `a`. -/
def Acts {T : Type*} [TopologicalSpace T] (F : T → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ A : (T →ᵇ ℝ) → (T →ᵇ ℝ), ContDiffAt ℝ ⊤ A (flat T a) ∧
    ∀ᶠ f in 𝓝 (flat T a), ∀ t, A f t = F t (f t)


namespace Acts

variable {T : Type*} [TopologicalSpace T] {F H : T → ℝ → ℝ} {a : ℝ}

theorem state : Acts (T := T) (fun _ x => x) a :=
  ⟨id, contDiffAt_id, Eventually.of_forall fun _ _ => rfl⟩

theorem scalar (b : ℝ) : Acts (T := T) (fun _ _ => b) a :=
  ⟨fun _ => flat T b, contDiffAt_const, Eventually.of_forall fun _ => flat_apply b⟩

theorem add (hF : Acts F a) (hH : Acts H a) :
    Acts (fun v x => F v x + H v x) a := by
  obtain ⟨G, hg, he⟩ := hF
  obtain ⟨J, hj, he'⟩ := hH
  refine ⟨_, hg.add hj, ?_⟩
  filter_upwards [he, he'] with f hf hf' v
  change G f v + J f v = _
  rw [hf, hf']

theorem mul (hF : Acts F a) (hH : Acts H a) :
    Acts (fun v x => F v x * H v x) a := by
  obtain ⟨G, hg, he⟩ := hF
  obtain ⟨J, hj, he'⟩ := hH
  refine ⟨_, hg.mul hj, ?_⟩
  filter_upwards [he, he'] with f hf hf' v
  change G f v * J f v = _
  rw [hf, hf']

theorem pow (hF : Acts F a) (n : ℕ) : Acts (fun v x => F v x ^ n) a := by
  obtain ⟨G, hg, he⟩ := hF
  refine ⟨_, hg.pow n, ?_⟩
  filter_upwards [he] with f hf v
  rw [BoundedContinuousFunction.pow_apply, hf]

theorem poly (hF : Acts F a) (P : Polynomial ℝ) :
    Acts (fun v x => P.eval (F v x)) a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n b =>
      simpa only [Polynomial.eval_monomial] using (scalar b).mul (hF.pow n)

theorem unit_of_lower_bound (g : T →ᵇ ℝ) {δ : ℝ}
    (hd : 0 < δ) (h : ∀ v, δ ≤ |g v|) : IsUnit g := by
  have hn (v : T) : g v ≠ 0 := abs_pos.mp (hd.trans_le (h v))
  let j := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => (g v)⁻¹)
    (g.continuous.inv₀ hn) δ⁻¹
    (fun v => by rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hd (h v))
  have hj : g * j = 1 := by ext v; exact mul_inv_cancel₀ (hn v)
  exact ⟨⟨g, j, hj, by rwa [mul_comm]⟩, rfl⟩

theorem inv (hF : Acts F a) {δ : ℝ} (hd : 0 < δ) (h : ∀ v, δ ≤ |F v a|) :
    Acts (fun v x => (F v x)⁻¹) a := by
  obtain ⟨G, hg, he⟩ := hF
  have h₀ : IsUnit (G (flat T a)) := by
    apply unit_of_lower_bound _ hd
    intro v
    rw [he.self_of_nhds, flat_apply]
    exact h v
  have hi : ContDiffAt ℝ ⊤ Ring.inverse (G (flat T a)) := by
    obtain ⟨w, hw⟩ := h₀
    rw [← hw]
    exact contDiffAt_ringInverse ℝ w
  refine ⟨Ring.inverse ∘ G, hi.comp _ hg, ?_⟩
  filter_upwards [he, hg.continuousAt.eventually (Units.isOpen.mem_nhds h₀)] with f hf hu v
  have hv := congrArg (fun z : T →ᵇ ℝ => z v) (Ring.mul_inverse_cancel (G f) hu)
  change G f v * Ring.inverse (G f) v = 1 at hv
  change Ring.inverse (G f) v = (F v (f v))⁻¹
  rw [← hf]
  exact eq_inv_of_mul_eq_one_right hv

theorem div (hF : Acts F a) {q : ℝ → ℝ} (hq : Acts (T := T) (fun _ x => q x) a)
    (hne : q a ≠ 0) : Acts (fun v x => F v x / q x) a := by
  simpa only [div_eq_mul_inv] using hF.mul (hq.inv (abs_pos.mpr hne) (fun _ => le_rfl))

theorem rational (P Q : Polynomial ℝ) (hq : Q.eval a ≠ 0) :
    Acts (T := T) (fun _ x => P.eval x / Q.eval x) a :=
  (state.poly P).div (state.poly Q) hq


theorem bounded (b : T →ᵇ ℝ) : Acts (fun t _ => b t) a :=
  ⟨fun _ => b, contDiffAt_const, Eventually.of_forall fun _ _ => rfl⟩

theorem sub (hF : Acts F a) (hH : Acts H a) :
    Acts (fun v x => F v x - H v x) a := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hF.add ((scalar (-1)).mul hH)

theorem div_lower (hF : Acts F a) (hH : Acts H a)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ v, δ ≤ |H v a|) :
    Acts (fun v x => F v x / H v x) a := by
  simpa only [div_eq_mul_inv] using hF.mul (hH.inv hd h)

end Acts

end Family

end Sextic.Passage
