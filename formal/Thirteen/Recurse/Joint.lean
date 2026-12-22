module

public import Thirteen.Recurse.Data

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open Set Filter Topology
open scoped NNReal

open scoped BigOperators
open Contraction Alphabet
variable {V B F : Type} {I : F → Finset B} {Q m b w : ℕ}

abbrev Joint (V : Type) (I : F → Finset B) (w : ℕ) := V ⊕ (Occ I × Fin w)

def jointPack (p : Pack V B w) (I : F → Finset B) : Pack (Joint V I w) (B ⊕ Occ I) w where
  block := Sum.elim (Sum.inl ∘ p.block) (Sum.inr ∘ Prod.fst)
  index := Sum.elim p.index Prod.snd
  inject := by
    rintro (v|⟨o,l⟩) (u|⟨z,k⟩) he
    · have hi := congrArg Prod.snd he
      exact congrArg Sum.inl (p.inject (Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
        hi))
    · cases (congrArg Prod.fst he)
    · cases (congrArg Prod.fst he)
    · have hi := congrArg Prod.snd he
      exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (congrArg Prod.fst he)) hi)

def original (z : Joint V I w → Bool) : V → Bool := z ∘ Sum.inl
def aux (z : Joint V I w → Bool) (o : Occ I) : Label w := fun k => z (Sum.inr (o,k))

def joints (V : Type) (I : F → Finset B) (w : ℕ) :
    ((V → Bool) × (∀ f, Arg w I f)) ≃ (Joint V I w → Bool) where
  toFun x := Sum.elim x.1 (fun (o,k) => x.2 o.1 o.2 k)
  invFun z := (original z,fun f y => aux z ⟨f,y⟩)
  left_inv _ := rfl
  right_inv _ := funext fun x => by cases x <;> rfl

variable (p : Pack V B w) (L : Layout I Q m b) (j : Fin Q) (g : Fin m)

def paint := color L j ∘ (jointPack p I).block
abbrev Input := {u // paint p L j u = g}

def childPack : Pack (Input p L j g) (Blocks L j g) w where
  block v := ⟨(jointPack p I).block v.val,v.2⟩
  index v := (jointPack p I).index v.val
  inject := by
    intro v u h
    have hi := congrArg Prod.snd h
    exact Subtype.ext ((jointPack p I).inject (Prod.ext
      (congrArg Subtype.val (congrArg Prod.fst h)) hi))

def liftC (c : V → ℝ) : Joint V I w → ℝ := Sum.elim c (fun _ => 1)
def liftD (d : V → ℝ) : Joint V I w → ℝ := Sum.elim d (fun _ => 0)

variable [Fintype V] [Fintype F]

theorem lift_mono (z : Joint V I w → Bool) (c d : V → ℝ) (s : ℝ) :
    mono (liftC c) (liftD d) z s = mono c d (original z) s := by
  simp [mono,liftC,liftD,Fintype.prod_sum_type,original]
  rfl

theorem lift_slope (z : Joint V I w → Bool) (d : V → ℝ) :
    slope (liftD d) z = slope d (original z) := by
  simp [slope,liftD,Fintype.sum_sum_type,original]
  rfl

end Thirteen.Recurse
