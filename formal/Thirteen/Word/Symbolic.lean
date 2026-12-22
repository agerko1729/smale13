module

public import Thirteen.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter
open scoped Topology

/-- Scalar maps depending on a small real parameter. -/
abbrev Family := ℝ → ℝ → ℝ

/-- The zeroth parameter coefficient uses only polynomial operations and exponentiation. -/
inductive Simple : (ℝ → ℝ) → Prop
  | const (a : ℝ) : Simple (fun _ => a)
  | label : Simple (fun x => x)
  | add {f g : ℝ → ℝ} : Simple f → Simple g → Simple (fun x => f x + g x)
  | mul {f g : ℝ → ℝ} : Simple f → Simple g → Simple (fun x => f x * g x)
  | exp {f : ℝ → ℝ} : Simple f → Simple (fun x => Real.exp (f x))

/-- A family that admits division of its parameter difference inside the same class. -/
inductive Sym : Family → Prop
  | const (a : ℝ) : Sym (fun _ _ => a)
  | label : Sym (fun _ x => x)
  | time : Sym (fun h _ => h)
  | add {f g : Family} : Sym f → Sym g → Sym (fun h x => f h x + g h x)
  | mul {f g : Family} : Sym f → Sym g → Sym (fun h x => f h x * g h x)
  | exp {f : Family} : Sym f → Sym (fun h x => Real.exp (f h x))
  | center {f : Family} {φ : ℝ → ℝ} : Sym f → (∀ x, f 0 x = 0) →
      AnalyticAt ℝ φ 0 → Sym (fun h x => φ (f h x))

variable {f g : Family}

theorem Sym.cont (hf : Sym f) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (0,x) := by
  induction hf with
  | const => exact continuousAt_const
  | label => exact continuousAt_snd
  | time => exact continuousAt_fst
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ ih => exact Real.continuous_exp.continuousAt.comp ih
  | center _ h0 hφ ih => exact hφ.continuousAt.comp_of_eq ih (h0 x)

theorem Sym.slice (hf : Sym f) : Simple (f 0) := by
  induction hf with
  | const a => exact .const a
  | label => exact .label
  | time => exact .const 0
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ ih => exact ih.exp
  | @center _ φ _ h0 _ _ => simpa only [h0] using Simple.const (φ 0)

theorem Simple.lift {p : ℝ → ℝ} (hp : Simple p) (hf : Sym f) :
    Sym (fun h x => p (f h x)) := by
  induction hp with
  | const a => exact .const a
  | label => exact hf
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ ih => exact ih.exp

theorem Sym.neg (hf : Sym f) : Sym (fun h x => -f h x) := by
  simpa only [neg_one_mul] using (Sym.const (-1)).mul hf

theorem Sym.sub (hf : Sym f) (hg : Sym g) : Sym (fun h x => f h x - g h x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Sym.pow (hf : Sym f) (n : ℕ) : Sym (fun h x => f h x ^ n) := by
  induction n with
  | zero => simpa using Sym.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Sym.subst {θ : Family} (hf : Sym f) (ht : Sym θ)
    (h0 : ∀ x, θ 0 x = 0) (hg : Sym g) :
    Sym (fun h x => f (θ h x) (g h x)) := by
  induction hf with
  | const a => exact .const a
  | label => exact hg
  | time => exact ht
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | exp _ ih => exact ih.exp
  | center _ hφ0 hφ ih => exact ih.center (by intro x; rw [h0, hφ0]) hφ

theorem Sym.comp (hf : Sym f) (hg : Sym g) : Sym (fun h x => f h (g h x)) :=
  hf.subst Sym.time (fun _ => rfl) hg

theorem analytic_dslope {φ : ℝ → ℝ} (hp : AnalyticAt ℝ φ 0) :
    AnalyticAt ℝ (dslope φ 0) 0 := by
  obtain ⟨_, h⟩ := hp
  exact ⟨_, h.has_fpower_series_dslope_fslope⟩

theorem slope_factor (φ : ℝ → ℝ) (a : ℝ) :
    φ a - φ 0 = a * dslope φ 0 a := by
  simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope φ 0 a).symm

theorem exp_diff (a b : ℝ) :
    Real.exp a - Real.exp b = (a-b) * (Real.exp b * dslope Real.exp 0 (a-b)) := by
  have he := slope_factor Real.exp (a-b)
  rw [Real.exp_zero] at he
  calc
    _ = Real.exp b * (Real.exp (a-b) - 1) := by rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    _ = _ := by rw [he]; ring

theorem Sym.peel (hf : Sym f) :
    ∃ u : Family, Sym u ∧ ∀ h x, f h x = f 0 x + h * u h x := by
  induction hf with
  | const a => exact ⟨_, .const 0, by simp⟩
  | label => exact ⟨_, .const 0, by simp⟩
  | time => exact ⟨_, .const 1, by simp⟩
  | add _ _ ih jh =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := jh
    refine ⟨_, hu.add hv, ?_⟩
    intro h x
    dsimp only
    rw [eu h x, ev h x]
    ring
  | mul hf hg ih jh =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := jh
    refine ⟨_, (hu.mul hg).add ((hf.slice.lift Sym.label).mul hv), ?_⟩
    intro h x
    dsimp only
    rw [eu h x, ev h x]
    ring
  | @exp f hf ih =>
    obtain ⟨u, hu, eu⟩ := ih
    have hg := hf.slice.lift Sym.label
    have hr := (hf.sub hg).center (fun x => sub_self (f 0 x))
      (analytic_dslope analyticAt_rexp)
    refine ⟨_, hu.mul (hg.exp.mul hr), ?_⟩
    intro h x
    dsimp only
    have e := exp_diff (f h x) (f 0 x)
    have ee : f h x - f 0 x = h * u h x := by rw [eu h x]; ring
    rw [ee] at e ⊢
    linear_combination e
  | @center f φ hf h0 hφ ih =>
    obtain ⟨u, hu, eu⟩ := ih
    refine ⟨_, hu.mul (hf.center h0 (analytic_dslope hφ)), ?_⟩
    intro h x
    dsimp only
    have e := slope_factor φ (f h x)
    have ee : f h x = h * u h x := by rw [eu h x, h0, zero_add]
    rw [h0, ee]
    rw [ee] at e
    linear_combination e

theorem Simple.divided {p : ℝ → ℝ} (hp : Simple p) (hf : Sym f) (hg : Sym g)
    (hf0 : ∀ x, f 0 x = x) (hg0 : ∀ x, g 0 x = x) :
    ∃ u : Family, Sym u ∧
      (∀ h x, p (f h x) - p (g h x) = (f h x - g h x) * u h x) ∧
      (∀ x, HasDerivAt p (u 0 x) x) := by
  induction hp with
  | const a => exact ⟨_, .const 0, by simp, fun x => hasDerivAt_const x a⟩
  | label => exact ⟨_, .const 1, by simp, fun x => hasDerivAt_id x⟩
  | add _ _ ih jh =>
    obtain ⟨u, hu, eu, du⟩ := ih
    obtain ⟨v, hv, ev, dv⟩ := jh
    refine ⟨_, hu.add hv, ?_, fun x => (du x).add (dv x)⟩
    intro h x
    dsimp only
    linear_combination eu h x + ev h x
  | @mul p q hp hq ih jh =>
    obtain ⟨u, hu, eu, du⟩ := ih
    obtain ⟨v, hv, ev, dv⟩ := jh
    refine ⟨_, (hu.mul (hq.lift hf)).add ((hp.lift hg).mul hv), ?_, ?_⟩
    · intro h x
      dsimp only
      linear_combination q (f h x) * eu h x + p (g h x) * ev h x
    · intro x
      rw [hf0, hg0]
      exact (du x).mul (dv x)
  | @exp p hp ih =>
    obtain ⟨u, hu, eu, du⟩ := ih
    have hq := ((hp.lift hf).sub (hp.lift hg)).center
      (by intro x; simp [hf0, hg0]) (analytic_dslope analyticAt_rexp)
    refine ⟨_, ((hp.lift hg).exp.mul hq).mul hu, ?_, ?_⟩
    · intro h x
      dsimp only
      rw [exp_diff, eu h x]
      ring
    · intro x
      simp only [hf0, hg0, sub_self, dslope_same, Real.deriv_exp, Real.exp_zero, mul_one]
      exact (du x).exp

/-- Exact identities on a neighborhood of every label at zero time. -/
def Near (P : ℝ → ℝ → Prop) : Prop :=
  ∀ x : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), P p.1 p.2

theorem Near.of_all {P : ℝ → ℝ → Prop} (h : ∀ t x, P t x) : Near P :=
  fun _ => .of_forall (fun p => h p.1 p.2)

theorem Near.subst {P : ℝ → ℝ → Prop} (hp : Near P) (hf : Sym f) (hg : Sym g)
    (hf0 : ∀ x, f 0 x = 0) : Near (fun h x => P (f h x) (g h x)) := by
  intro x
  have ht := ((hf.cont x).prodMk (hg.cont x)).tendsto
  simp only [hf0] at ht
  exact ht.eventually (hp _)

theorem Near.comp {P : ℝ → ℝ → Prop} (hp : Near P) (hf : Sym f) :
    Near (fun h x => P h (f h x)) :=
  hp.subst Sym.time hf (fun _ => rfl)

theorem Near.zero {P : ℝ → ℝ → Prop} (hp : Near P) (x : ℝ) : P 0 x :=
  (hp x).self_of_nhds

/-- A label shift of order k stays divisible by the same parameter power.
    The cofactor at zero is given by the ordinary chain rule. -/
theorem Sym.shift (hf : Sym f) (hg : Sym g) (hf0 : ∀ x, f 0 x = x)
    (hg0 : ∀ x, g 0 x = x) {r q : Family} (hr : Sym r) (hq : Sym q) (k : ℕ)
    (e : Near (fun h x => f h x - g h x = h^k * q h x)) :
    ∃ v : Family, Sym v ∧ Near (fun h x =>
      r h (f h x) - r h (g h x) = h^k * v h x) ∧
      ∀ x, v 0 x = deriv (r 0) x * q 0 x := by
  induction k generalizing r q with
  | zero =>
    refine ⟨_, (hr.comp hf).sub (hr.comp hg), Near.of_all (by simp), ?_⟩
    intro x
    have hx := e.zero x
    simp only [hf0, hg0, sub_self, pow_zero, one_mul] at hx
    simp [hf0, hg0, ← hx]
  | succ k ih =>
    obtain ⟨a, ha, ea⟩ := hr.peel
    obtain ⟨u, hu, eu, du⟩ := hr.slice.divided hf hg hf0 hg0
    have he : Near (fun h x => f h x - g h x = h^k * (h * q h x)) := by
      simpa only [pow_succ, mul_assoc] using e
    obtain ⟨w, hw, ew, dw⟩ := ih ha (Sym.time.mul hq) he
    refine ⟨_, (hu.mul hq).add hw, ?_, ?_⟩
    · intro x
      filter_upwards [e x, ew x] with p ep wp
      obtain ⟨h, y⟩ := p
      dsimp only at *
      rw [ea h (f h y), ea h (g h y)]
      have su := eu h y
      rw [ep] at su
      rw [pow_succ] at su ⊢
      linear_combination su + h * wp
    · intro x
      simp only [dw, zero_mul, mul_zero, add_zero, (du x).deriv]

end Thirteen.Word
