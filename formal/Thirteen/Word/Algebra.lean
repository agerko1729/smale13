module

public import Thirteen.Word.Elementary

@[expose] public section

noncomputable section
namespace Thirteen.Word

open scoped BigOperators

def timesExp (c a : ℝ) (f : ℝ → ℝ) (x : ℝ) := c * Real.exp (a*x) * f x

structure Strong (L : ℕ) (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  weighted : ∀ c a, Builds L (timesExp c a f)

variable {L M : ℕ} {f g : ℝ → ℝ}

theorem Strong.unweight (hf : Strong L f) : Builds L f := by
  have he : timesExp 1 0 f = f := by funext x; simp [timesExp]
  rw [← he]
  exact hf.weighted _ _

theorem Strong.mono (hf : Strong L f) (hl : L ≤ M) : Strong M f :=
  ⟨hf.diff, fun c a => (hf.weighted c a).mono hl⟩

theorem strong_zero : Strong 0 (fun _ => 0) := by
  refine ⟨differentiable_const _, ?_⟩
  intro c a
  have he : timesExp c a (fun _ => 0) = fun _ => 0 := by funext x; simp [timesExp]
  rw [he]
  exact builds_zero

theorem strong_atom (p q : ℝ) : Strong 3 (fun x => p * Real.exp (q*x)) := by
  refine ⟨by fun_prop, ?_⟩
  intro c a
  have he : timesExp c a (fun x => p * Real.exp (q*x)) =
      fun x => (c*p) * Real.exp ((a+q)*x) := by
    funext x
    simp only [timesExp, add_mul, Real.exp_add]
    ring
  rw [he]
  exact builds_exp _ _

theorem strong_one : Strong 3 (fun _ => 1) := by
  simpa using strong_atom 1 0

theorem Strong.add (hf : Strong L f) (hg : Strong M g) :
    Strong (L+M) (fun x => f x + g x) := by
  refine ⟨hf.diff.add hg.diff, ?_⟩
  intro c a
  have he : timesExp c a (fun x => f x + g x) =
      (fun x => timesExp c a f x + timesExp c a g x) := by
    funext x; exact mul_add _ _ _
  rw [he]
  exact (hf.weighted c a).add (hg.weighted c a)

theorem deriv_timesExp (hf : Differentiable ℝ f) (c a x : ℝ) :
    deriv (timesExp c a f) x = c * Real.exp (a*x) * (a*f x + deriv f x) := by
  have he := ((((hasDerivAt_id x).const_mul a).exp.const_mul c).mul (hf x).hasDerivAt).deriv
  change deriv (timesExp c a f) x = _ at he
  rw [he]
  simp only [id_eq, mul_one]
  ring

theorem bracket_timesExp (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c d a b x : ℝ) :
    bracket (timesExp c a f) (timesExp d b g) x =
      c*d*Real.exp ((a+b)*x) * (bracket f g x + (b-a)*f x*g x) := by
  unfold bracket
  rw [deriv_timesExp hf, deriv_timesExp hg]
  simp only [timesExp, add_mul, Real.exp_add]
  ring

/-- Two brackets with opposite signs cancel the derivatives exactly. -/
theorem Strong.mul (hf : Strong L f) (hg : Strong M g) :
    Strong (4*(L+M)) (fun x => f x * g x) := by
  refine ⟨hf.diff.mul hg.diff, ?_⟩
  intro c a
  have h₁ := (hf.weighted (c/2) a).bracket (hg.weighted 1 0)
  have h₂ := (hf.weighted (-c/2) (a+1)).bracket (hg.weighted 1 (-1))
  have he : timesExp c a (fun x => f x * g x) = fun x =>
      bracket (timesExp (c/2) a f) (timesExp 1 0 g) x +
      bracket (timesExp (-c/2) (a+1) f) (timesExp 1 (-1) g) x := by
    funext x
    rw [bracket_timesExp hf.diff hg.diff, bracket_timesExp hf.diff hg.diff]
    simp only [timesExp, add_zero, add_neg_cancel_right]
    ring
  rw [he]
  exact (h₁.add h₂).mono (by omega)

theorem strong_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (hf : ∀ i, Strong L (F i)) :
    Strong (L*s.card) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using strong_zero
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    exact ((hf a).add ih).mono (by rw [Nat.mul_add, mul_one]; omega)

theorem strong_prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (hL : 3 ≤ L)
    (hf : ∀ i, Strong L (F i)) :
    Strong (L*8^s.card) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using strong_one.mono hL
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    apply ((hf a).mul ih).mono
    have hh : L ≤ L*8^s.card := by
      simpa using Nat.mul_le_mul_left L (Nat.one_le_pow _ _ (by decide : 0 < 8))
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem sps_builds {k m t : ℕ} (ht : 0 < t)
    (c b : Fin k → Fin m → Fin t → ℝ) :
    Builds (3*k*t*8^m) (SPS k m t c b) := by
  let F := fun i j x => ∑ a, c i j a * Real.exp (b i j a * x)
  have hf (i : Fin k) (j : Fin m) : Strong (3*t) (F i j) := by
    simpa [F] using strong_sum Finset.univ (fun a => strong_atom (c i j a) (b i j a))
  have hg (i : Fin k) : Strong (3*t*8^m) (fun x => ∏ j, F i j x) := by
    simpa using strong_prod Finset.univ (show 3 ≤ 3*t by omega) (hf i)
  have h := (strong_sum Finset.univ hg).unweight
  rw [Finset.card_fin, show 3*t*8^m*k = 3*k*t*8^m by ring] at h
  exact h

end Thirteen.Word
