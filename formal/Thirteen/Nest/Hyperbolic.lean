module

public import Thirteen.Nest.Upgrade
public import Thirteen.Nest.Slopes

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- A linear tilt gives regular fixed points while preserving strict
sign alternation and the exact degree of the monic primitive. -/
theorem paired_hyperbolic {F : Polynomial ℝ} {μ : ℝ} {d R : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hp : Paired F μ R) : ManyNestedHyperbolic d R := by
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  have hf := normalized_zero F μ w
  exact h.upgrade hm he hf hn (return_slopes hf)

#print axioms paired_hyperbolic

end Thirteen.Classic
