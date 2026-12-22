module

public import Thirteen.Classic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

variable {μ T : ℝ} {P A : ℝ → ℝ}

theorem Lower.neg (h : Lower μ T P A) : Upper μ T (fun x => -P x) (fun x => -A x) := by
  refine ⟨h.cont.neg, congrArg Neg.neg h.peak, fun x hx => neg_lt_neg (h.below x hx),?_⟩
  intro x hx
  refine (h.deriv x hx).fun_neg.congr_deriv ?_
  ring

theorem Upper.neg (h : Upper μ T P A) : Lower μ T (fun x => -P x) (fun x => -A x) := by
  refine ⟨h.cont.neg, congrArg Neg.neg h.peak, fun x hx => neg_lt_neg (h.above x hx),?_⟩
  intro x hx
  refine (h.deriv x hx).fun_neg.congr_deriv ?_
  ring

end Thirteen.Classic
