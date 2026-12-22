module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

/- Adapted from A. Gerko, hilbert-16-uniform, Hilbert16/Basic.lean. -/

/-!
# Real polynomial fields, periodic orbits and the Hilbert number

The imports match Challenge.lean so that Lean elaborates the same implicit
arguments and auxiliary proof terms in the two definitions of `Solves`.

The finite products have the usual product topology. A cycle is an entire image
set. The bound uses extended natural cardinality, so an infinite set violates
every natural bound. `TheoremA` names uniform finiteness as in the
source project. The lower bound here does not assume uniform finiteness.
-/

noncomputable section
open Set
namespace Hilbert16

abbrev Plane := Fin 2 → ℝ
abbrev Field := Fin 2 → MvPolynomial (Fin 2) ℝ

def velocity (V : Field) (x : Plane) : Plane :=
  fun i ↦ MvPolynomial.eval x (V i)

def DegreeLE (V : Field) (d : ℕ) : Prop :=
  ∀ i, (V i).totalDegree ≤ d

def Solves (V : Field) (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt γ (velocity V (γ t)) t

def PeriodicOrbit (V : Field) (C : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, Solves V γ ∧ (∃ t, γ t ≠ γ 0) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ range γ = C

/-- Isolation is among *all* periodic orbits contained in the neighborhood. -/
def LimitCycle (V : Field) (C : Set Plane) : Prop :=
  PeriodicOrbit V C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
    ∀ D, PeriodicOrbit V D → D ⊆ U → D = C

def limitCycles (V : Field) : Set (Set Plane) := {C | LimitCycle V C}

def DegreeBound (d B : ℕ) : Prop :=
  ∀ V : Field, DegreeLE V d → (limitCycles V).encard ≤ (B : ℕ∞)

def TheoremA : Prop := ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, DegreeBound d B

def hilbertNumber (d : ℕ) : ℕ∞ :=
  ⨆ (V : Field) (_ : DegreeLE V d), (limitCycles V).encard

theorem degreeBound_iff (d B : ℕ) :
    DegreeBound d B ↔ hilbertNumber d ≤ (B : ℕ∞) := by
  simp only [DegreeBound, hilbertNumber, iSup_le_iff]

theorem theoremA_iff :
    TheoremA ↔ ∀ d : ℕ, 1 ≤ d → hilbertNumber d < ⊤ := by
  constructor
  · intro h d hd
    obtain ⟨B, hB⟩ := h d hd
    exact lt_of_le_of_lt ((degreeBound_iff d B).mp hB) (ENat.natCast_lt_top B)
  · intro h d hd
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp (h d hd).ne
    exact ⟨B, (degreeBound_iff d B).mpr hB.ge⟩

theorem PeriodicOrbit.isCompact {V : Field} {C : Set Plane} (h : PeriodicOrbit V C) :
    IsCompact C := by
  obtain ⟨γ, hγ, _, ⟨T, hT, hp⟩, rfl⟩ := h
  rw [← hp.image_Icc hT 0]
  exact isCompact_Icc.image (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt)

theorem PeriodicOrbit.nonempty {V : Field} {C : Set Plane} (h : PeriodicOrbit V C) :
    C.Nonempty := by
  obtain ⟨γ, _, _, _, rfl⟩ := h
  exact ⟨γ 0, mem_range_self 0⟩

end Hilbert16
