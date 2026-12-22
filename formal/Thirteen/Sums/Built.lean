module

public import Thirteen.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

/-- Shifted power in the logarithmic coordinate. -/
def mode (e : ℝ) (x : ℝ) := Real.exp (e*x)

def lie (f g : ℝ → ℝ) (x : ℝ) := f x * deriv g x - g x * deriv f x

/-- Grammar for differences of two words of positive scalar passages.
The indices bound profile degree, half the order of cancellation and word length. -/
inductive Built (Q : ℕ) : ℕ → ℕ → (ℝ → ℝ) → Prop where
  | atom {q j : ℕ} (he : Even q) (ho : Odd j) (h : j < q) (hd : q ≤ Q) :
      Built Q 1 1 (mode (-3 + (j : ℝ)/q))
  | zero {r : ℕ} (hr : 0 < r) : Built Q r 0 (fun _ => 0)
  | mono {r L M : ℕ} {f : ℝ → ℝ} (hf : Built Q r L f) (h : L ≤ M) : Built Q r M f
  | scale {r L : ℕ} {f : ℝ → ℝ} (hf : Built Q r L f) (c : ℝ) :
      Built Q r L (fun x => c * f x)
  | add {r L M : ℕ} {f g : ℝ → ℝ} (hf : Built Q r L f) (hg : Built Q r M g) :
      Built Q r (L+M) (fun x => f x + g x)
  | bracket {r s L M : ℕ} {f g : ℝ → ℝ} (hf : Built Q r L f) (hg : Built Q s M g)
      (h : s ≤ r) : Built Q (r+s) (2^(2*s+1)*(L+M)) (lie f g)

end Thirteen.Sums
