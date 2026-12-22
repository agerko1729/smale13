module

public import Thirteen.Lie.Lift
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Set Filter Topology

namespace Stage

abbrev lo : ℝ := -(Real.pi/2)
abbrev hi : ℝ := Real.pi/2
abbrev I := Icc lo hi
abbrev E := C(I,ℝ)
theorem lt : lo < hi := by unfold lo hi; linarith [Real.pi_pos]

def endpoint : I := ⟨hi,lt.le,le_rfl⟩
def wide (f : E) : C(ℝ,ℝ) := ContinuousMap.IccExtend lt.le f
def prim (f : E) (x : ℝ) := ∫ t in lo..x, wide f t

theorem wide_here (f : E) (t : I) : wide f t = f t := by
  simp [wide]

theorem prim_deriv (f : E) (x : ℝ) : HasDerivAt (prim f) (wide f x) x :=
  ((wide f).continuous.integral_hasStrictDerivAt lo x).hasDerivAt

theorem prim_cont (f : E) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv f t).continuousAt

def primitiveL : E →ₗ[ℝ] E where
  toFun f := ⟨_, (prim_cont f).comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add ((wide f).continuous.intervalIntegrable _ _)
      ((wide g).continuous.intervalIntegrable _ _)
  map_smul' a f := by
    ext t
    exact intervalIntegral.integral_const_mul _ _


def primitive : E →L[ℝ] E := primitiveL.mkContinuous (hi-lo) (by
  intro f
  have hl : 0 ≤ hi-lo := sub_nonneg.mpr lt.le
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖prim f t‖ ≤ _
  calc
    _ ≤ ‖f‖ * |(t:ℝ)-lo| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _ => f.norm_coe_le_norm (Set.projIcc lo hi lt.le x))
    _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr t.property.1),mul_comm]; gcongr; exact t.property.2)

def operator (A B : E) : E →L[ℝ] E :=
  (ContinuousLinearMap.mul ℝ E B).comp (primitive.comp (ContinuousLinearMap.mul ℝ E A))

def outlet (A : E) : E →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ endpoint).comp (primitive.comp (ContinuousLinearMap.mul ℝ E A))

theorem op_apply (A B v : E) (t : I) : operator A B v t = B t * prim (A*v) t := rfl

theorem out_apply (A v : E) : outlet A v = prim (A*v) hi := rfl

theorem outlet_pos (A v : E) (h : ∀ t : I, 0 ≤ A t * v t) (k : ∃ t : I, 0 < A t * v t) :
    0 < outlet A v := by
  apply intervalIntegral.integral_pos lt (wide (A*v)).continuous.continuousOn
  · intro t ht
    let x : I := ⟨t,ht.1.le,ht.2⟩
    change 0 ≤ wide (A*v) x
    rw [wide_here]
    exact h x
  · obtain ⟨t,ht⟩ := k
    exact ⟨t,t.property,by rwa [wide_here]⟩

end Stage

end
end Thirteen.Lie
