module

public import Thirteen.Classic.Statement
public import Mathlib.Topology.Connected.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- Union of the bounded components of the complement. -/
def Inside (C : Set Point) : Set Point :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

/-- Each curve has one bounded complementary component containing the origin.
The curves and their interiors are strictly nested, outermost first. -/
def Nested {N : ℕ} (C : Fin N → Set Point) : Prop :=
  (∀ i, 0 ∈ Inside (C i) ∧ connectedComponentIn (C i)ᶜ 0 = Inside (C i)) ∧
  (∀ i j, i < j → C j ∪ Inside (C j) ⊆ Inside (C i))

/-- A transverse first return to the negative vertical ray. -/
def FirstReturn (f : Polynomial ℝ) (y s : ℝ) : Prop :=
  y < 0 ∧ s < 0 ∧ rhs f ![0, y] 0 ≠ 0 ∧ rhs f ![0, s] 0 ≠ 0 ∧
  ∃ T : ℝ, ∃ z : ℝ → Point, 0 < T ∧ z 0 = ![0, y] ∧ z T = ![0, s] ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (rhs f (z t)) t) ∧
    ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ 0 < z t 1

/-- Isolation and hyperbolicity witnessed by a transverse local first-return map. -/
def HyperbolicCycle (f : Polynomial ℝ) (C : Set Point) : Prop :=
  IsolatedCycle f C ∧ ∃ y : ℝ, ∃ P : ℝ → ℝ, ∃ a : ℝ, ![0, y] ∈ C ∧ P y = y ∧
    0 < a ∧ a ≠ 1 ∧ HasDerivAt P a y ∧ ∀ᶠ s in 𝓝 y, FirstReturn f s (P s)

def ManyNested (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ (∀ i, IsolatedCycle f (C i)) ∧ Nested C

def ManyNestedHyperbolic (d N : ℕ) : Prop :=
  ∃ f : Polynomial ℝ, f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
    ∃ C : Fin N → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle f (C i)) ∧ Nested C

theorem ManyNestedHyperbolic.forget {d N : ℕ} : ManyNestedHyperbolic d N → ManyNested d N := by
  rintro ⟨f,hm,hd,h0,C,hi,hc,hn⟩
  exact ⟨f,hm,hd,h0,C,hi,fun i => (hc i).1,hn⟩

theorem ManyNested.forget {d N : ℕ} : ManyNested d N → ManyCycles d N := by
  rintro ⟨f,hm,hd,h0,C,hi,hc,_⟩
  exact ⟨f,hm,hd,h0,C,hi,hc⟩

end Thirteen.Classic
