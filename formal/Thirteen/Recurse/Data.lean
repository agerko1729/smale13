module

public import Thirteen.Alphabet.Assemble

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open Set Filter Topology
open scoped NNReal

open scoped BigOperators
open Contraction Alphabet

variable {V B F : Type} {I : F → Finset B} {Q m b w : ℕ} (L : Layout I Q m b)
  (j : Fin Q) (g : Fin m)

/-- New labels transmit the arguments of the original tables. -/
def color : B ⊕ Occ I → Fin m := Sum.elim (part L j) (fun o => owner L j o.1)
abbrev Blocks := {z : B ⊕ Occ I // color L j z = g}
abbrev Tables (F : Type) (Q m b : ℕ) := F ⊕ Box Q m b

def fullScope [Fintype F] [DecidableEq F] [DecidableEq B] : Tables F Q m b → Finset (B ⊕ Occ I)
  | Sum.inl f => (Finset.univ.filter fun o : Occ I => o.1 = f).image Sum.inr
  | Sum.inr k =>
    let S := Finset.univ.filter fun o : Occ I => (L.place o).1 = k
    S.image Sum.inr ∪ S.image (fun o => Sum.inl (idV I o))

def scopes [Fintype F] [DecidableEq F] [DecidableEq B] (f : Tables F Q m b) :
    Finset (Blocks L j g) := (fullScope L f).subtype (fun z => color L j z = g)

structure Small (N J : ℕ) [Fintype B] [Fintype F] [DecidableEq B] (I : F → Finset B) : Prop where
  size : Fintype.card B ≤ N
  total : ∑ f, (I f).card ≤ N
  width : ∀ f, (I f).card ≤ J
  degree : ∀ v, (Finset.univ.filter fun f => v ∈ I f).card ≤ J

/-- Depth counts layers of sums of products. The cost multiplies
the maximum child cost by the number of outer terms. -/
inductive Computed (Z : ℝ → Prop) : ℕ → ℕ → (ℝ → ℝ) → Prop where
  | leaf {U : Type} [Fintype U] [Nonempty U] (c d : U → ℝ) (hd : ∀ i, Z (d i)) :
      Computed Z 0 (Fintype.card U) (fun s => ∑ i, c i * Real.exp (d i * s))
  | node {U : Type} [Fintype U] [Nonempty U] {r L : ℕ} (f : U → Fin 64 → ℝ → ℝ)
      (hf : ∀ i g, Computed Z r L (f i g)) :
      Computed Z (r+1) (Fintype.card U * L) (fun s => ∑ i, ∏ g, f i g s)
  | scale {r L : ℕ} {f : ℝ → ℝ} (hf : Computed Z r L f) (c : ℝ) :
      Computed Z r L (fun s => c * f s)
  | mono {r L K : ℕ} {f : ℝ → ℝ} (hf : Computed Z r L f) (h : L ≤ K) :
      Computed Z r K f

end Thirteen.Recurse
