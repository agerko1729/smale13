module

public import Thirteen.Clique.Data
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {I E A B : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Lane (A B : Type) := (A × A) × B
abbrev Rect (A B : Type) := (A × A) × Lane A B

variable (v : A × A ≃ I) (e : B × Bool ≃ E)

def rearrange : Rect A B × Bool ≃ (A × A) × (A × A) × (B × Bool) where
  toFun
    | (((i,k),((j,l),b)),false) => ((i,j),(k,l),(b,false))
    | (((i,k),((j,l),b)),true) => ((i,l),(k,j),(b,true))
  invFun
    | ((i,j),(k,l),(b,false)) => (((i,k),((j,l),b)),false)
    | ((i,j),(k,l),(b,true)) => (((i,k),((l,j),b)),true)
  left_inv := by rintro ⟨⟨⟨_,_⟩,⟨⟨_,_⟩,_⟩⟩,_|_⟩ <;> rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩,_,_|_⟩ <;> rfl

def edges : Rect A B × Bool ≃ I × I × E :=
  rearrange.trans (v.prodCongr (v.prodCongr e))

def primary {M : Type} (f : I → I → E → M) (q : Rect A B) : M :=
  f (v (q.1.1,q.2.1.1)) (v (q.1.2,q.2.1.2)) (e (q.2.2,false))

def secondary {M : Type} (f : I → I → E → M) (q : Rect A B) : M :=
  f (v (q.1.1,q.2.1.2)) (v (q.1.2,q.2.1.1)) (e (q.2.2,true))

omit [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
@[to_additive]
theorem prod_grid {M : Type} [CommMonoid M] (f : I → I → E → M) :
    (∏ i, ∏ j, ∏ p, f i j p) =
      ∏ q : Rect A B, primary v e f q * secondary v e f q := by
  let g : I × I × E → M := fun x => f x.1 x.2.1 x.2.2
  have h := (edges v e).prod_comp g
  rw [Fintype.prod_prod_type] at h
  have he : (∏ x, g x) = ∏ i, ∏ j, ∏ p, f i j p := by simp [g, Fintype.prod_prod_type]
  rw [← he, ← h]
  refine Finset.prod_congr rfl fun q _ => ?_
  rcases q with ⟨⟨i,k⟩,⟨j,l⟩,b⟩
  rw [Fintype.prod_bool, mul_comm]
  rfl

abbrev Profiles (w : Weights I E) := (i : I) → States w i
abbrev Group (w : Weights I E) (i : A) := (j : A) → States w (v (i,j))

def sections (w : Weights I E) : Profiles w ≃ ((i : A) → Group v w i) :=
  ((Equiv.piCongrLeft (States w) v).symm).trans
    { toFun f i j := f (i,j)
      invFun f ij := f ij.1 ij.2
      left_inv _ := rfl
      right_inv _ := rfl }

omit [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] in
theorem sections_apply (w : Weights I E) (x : Profiles w) (i j : A) :
    sections v w x i j = x (v (i,j)) := rfl

def flip : Rect A B ≃ Rect A B where
  toFun q := (q.2.1,q.1,q.2.2)
  invFun q := (q.2.1,q.1,q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def transpose := (Equiv.prodComm A A).trans v

omit [DecidableEq I] [DecidableEq A] in
@[to_additive]
theorem prod_axes {M : Type} [CommMonoid M] (f : I → M) :
    (∏ i, f i) = ∏ a, ∏ b, f (v (a,b)) := by
  rw [← v.prod_comp, Fintype.prod_prod_type]

end Thirteen.Clique
