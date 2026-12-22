module

public import Thirteen.Variation.Direction
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Hilbert16 Sextic.Degree

/-- The return increases strictly with the initial ordinate and with
the added linear coefficient, in the negative-ray coordinates. -/
theorem return_slopes {f : Polynomial ℝ} (hf : f.eval 0 = 0)
    {p r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (drifting f p) 0 r s T z) :
    0 < deriv (ret f p) r ∧ 0 < deriv (fun w => ret f w r) p := by
  have hd (x : ℝ) : HasDerivAt (fun u => x+u) 1 0 := (hasDerivAt_id' 0).const_add x
  constructor
  · have H := Variation.direction hf h (l := fun _ => p) (w := fun u => r+u)
      contDiff_const (contDiff_const.add contDiff_id) rfl (add_zero r)
      (hasDerivAt_const _ _) (hd r) le_rfl zero_le_one (Or.inr zero_lt_one)
    rwa [deriv_comp_const_add,add_zero] at H
  · have H := Variation.direction hf h (l := fun u => p+u) (w := fun _ => r)
      (contDiff_const.add contDiff_id) contDiff_const (add_zero p) rfl
      (hd p) (hasDerivAt_const _ _) zero_le_one le_rfl (Or.inl zero_lt_one)
    rwa [deriv_comp_const_add (fun w => ret f w r) p 0,add_zero] at H

#print axioms return_slopes

end Thirteen.Classic
