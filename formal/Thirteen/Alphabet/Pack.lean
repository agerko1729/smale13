module

public import Thirteen.Contraction.Partition

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section


open Contraction

/-- Pack the raw variables into disjoint words with possible empty slots. -/
structure Pack (V B : Type) (w : ℕ) where
  block : V → B
  index : V → Fin w
  inject : Function.Injective (fun v => (block v,index v))

variable {V B : Type} {m w : ℕ} (p : Pack V B w)

abbrev Label (w : ℕ) := Fin w → Bool

def assign (x : V → Bool) (b : B) (i : Fin w) : Bool :=
  Function.extend (fun v => (p.block v, p.index v)) x (fun _ => false) (b,i)

theorem assign_apply (x : V → Bool) (v : V) :
    assign p x (p.block v) (p.index v) = x v := p.inject.extend_apply _ _ _

def hot (x : V → Bool) (l : Label w) (b : B) : Bool := decide (assign p x b = l)

variable (part : B → Fin m) (g : Fin m) (x : V → Bool)

def feature (l : Label w) := restrict part g (hot p x l)

theorem assign_restrict (b : B) (hb : part b = g) :
    assign p (restrict (part ∘ p.block) g x) b = assign p x b := by
  funext i
  by_cases h : ∃ v, (p.block v,p.index v) = (b,i)
  · obtain ⟨v,hv⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    simp [assign_apply, restrict, hb]
  simp only [assign, Function.extend_apply', h, not_false_eq_true]

theorem feature_restrict (l : Label w) :
    feature p part g (restrict (part ∘ p.block) g x) l = feature p part g x l := by
  funext b
  by_cases hb : part b = g
  · simp [feature, restrict, hot, assign_restrict p part g x b hb, hb]
  · simp [feature, restrict, hb]


variable [Fintype V] [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem block_size (b : B) : vol p.block b ≤ w := by
  let f (v : {v // p.block v = b}) := p.index v.val
  have hin : Function.Injective f := fun v u h =>
    Subtype.ext (p.inject (Prod.ext (v.2.trans u.2.symm) h))
  simpa [Fintype.card_subtype, vol] using Fintype.card_le_of_injective f hin

theorem packed_size : vol (part ∘ p.block) g ≤ vol part g * w := by
  rw [← vol_comp]
  simpa [vol] using Finset.sum_le_sum (s := Finset.univ.filter fun b => part b = g)
    (fun b _ => block_size p b)

end
end Thirteen.Alphabet
