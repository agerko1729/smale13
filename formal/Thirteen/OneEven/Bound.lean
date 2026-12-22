module

public import Thirteen.Factory.Board

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology
open scoped BigOperators

/-- Bounds on the value and first derivative at a point. -/
structure Bound (f : ℝ → ℝ) (t a b : ℝ) : Prop where
  df : DifferentiableAt ℝ f t
  value : |f t| ≤ a
  slope : |deriv f t| ≤ b

namespace Bound
variable {f g : ℝ → ℝ} {t a b c d : ℝ}

theorem ofd {e : ℝ} (h : HasDerivAt f e t) (hv : |f t| ≤ a) (hd : |e| ≤ b) :
    Bound f t a b := ⟨h.differentiableAt,hv,h.deriv.symm ▸ hd⟩

theorem pos (hf : Bound f t a b) : 0 ≤ a := (abs_nonneg _).trans hf.value
theorem pos' (hf : Bound f t a b) : 0 ≤ b := (abs_nonneg _).trans hf.slope

theorem relax (hf : Bound f t a b) (hv : |f t| ≤ c) (hd : b ≤ d) :
    Bound f t c d := ⟨hf.df,hv,hf.slope.trans hd⟩

theorem mono (hf : Bound f t a b) (hv : a ≤ c) (hd : b ≤ d) :
    Bound f t c d := hf.relax (hf.value.trans hv) hd

theorem const (t : ℝ) {v : ℝ} (hv : |v| ≤ a) : Bound (fun _ => v) t a 0 :=
  ofd (hasDerivAt_const _ _) hv (by simp)

theorem sub (hf : Bound f t a b) (hg : Bound g t c d) :
    Bound (fun t => f t - g t) t (a+c) (b+d) :=
  ofd (hf.df.hasDerivAt.sub hg.df.hasDerivAt)
    ((abs_sub _ _).trans (add_le_add hf.value hg.value))
    ((abs_sub _ _).trans (add_le_add hf.slope hg.slope))

theorem add (hf : Bound f t a b) (hg : Bound g t c d) :
    Bound (fun t => f t + g t) t (a+c) (b+d) :=
  ofd (hf.df.hasDerivAt.add hg.df.hasDerivAt)
    ((abs_add_le _ _).trans (add_le_add hf.value hg.value))
    ((abs_add_le _ _).trans (add_le_add hf.slope hg.slope))

theorem mul (hf : Bound f t a b) (hg : Bound g t c d) :
    Bound (fun t => f t * g t) t (a*c) (b*c+a*d) := by
  refine ofd (hf.df.hasDerivAt.mul hg.df.hasDerivAt) ?_ ?_
  · rw [abs_mul]
    exact mul_le_mul hf.value hg.value (abs_nonneg _) hf.pos
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hf.slope hg.value (abs_nonneg _) hf.pos')
      (mul_le_mul hf.value hg.slope (abs_nonneg _) hf.pos)

theorem scale (hf : Bound f t a b) {k : ℝ} (hk : |k| ≤ c) :
    Bound (fun t => k*f t) t (c*a) (c*b) := by
  simpa using (const t hk).mul hf

theorem divc (hf : Bound f t a b) {k : ℝ} (hk : |k⁻¹| ≤ c) :
    Bound (fun t => f t/k) t (c*a) (c*b) := by
  simpa [div_eq_mul_inv,mul_comm] using hf.scale hk

theorem comp (hf : Bound f (g t) a b) (hg : Bound g t c d) :
    Bound (fun t => f (g t)) t a (b*d) := by
  refine ofd (hf.df.hasDerivAt.comp t hg.df.hasDerivAt) hf.value ?_
  rw [abs_mul]
  exact mul_le_mul hf.slope hg.slope (abs_nonneg _) hf.pos'

theorem pow (hf : Bound f t 1 b) (n : ℕ) : Bound (fun t => f t ^ n) t 1 (n*b) := by
  induction n with
  | zero => simpa using const t (by norm_num : |(1:ℝ)| ≤ 1)
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Bound (f i) t 1 b) :
    Bound (fun t => ∏ i ∈ s, f i t) t 1 (s.card*b) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const t (by norm_num : |(1:ℝ)| ≤ 1)
  | @insert i s he ih =>
    have h := (hf i (by simp)).mul (ih fun j hj => hf j (by simp [hj]))
    simpa [he,add_mul,add_comm] using h

theorem one_sub (hf : Bound f t a b) (hv : 0 ≤ f t) (hv' : f t ≤ 2) :
    Bound (fun t => 1-f t) t 1 b := by
  refine ofd (hf.df.hasDerivAt.const_sub 1) ?_ (by simpa using hf.slope)
  rw [abs_le]
  constructor <;> linarith

end Bound
end Thirteen.Classic.OneEven
