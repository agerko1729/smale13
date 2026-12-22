module

public import Thirteen.Clique.Grid
public import Thirteen.Clique.Flatten
public import Thirteen.Cross.Type

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {I E A B : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Aux (w : Weights I E) := (i j : I) → (e : E) → Fin ((w i j e + 1)^2)
abbrev AuxL (w : Weights I E) (X : I → Type) :=
  (i j : I) → (e : E) → Fin ((w i j e + 1)^2) → Nat.Partition (w i j e) → X i → ℝ
abbrev AuxR (w : Weights I E) (X : I → Type) :=
  (i j : I) → (e : E) → Fin ((w i j e + 1)^2) → Nat.Partition (w i j e) → X j → ℝ

/-- One chosen orientation of a collection of crossed channels. -/
structure Frame (w : Weights I E) (A B : Type) where
  vert : A × A ≃ I
  next : Weights A (Lane A B)
  l : AuxL next (Group vert w)
  r : AuxR next (Group vert w)

namespace Frame
variable {w : Weights I E} (F : Frame w A B) (T : Tables w)

def amplitude (x : Profiles w) : ℝ :=
  ∏ i, ∏ j, ∏ e, ∑ h, ∑ p,
    F.l i j e h p (sections F.vert w x i) * F.r i j e h p (sections F.vert w x j)

def packet (i : A) (z : Group F.vert w i) (s : ℝ) := ∏ j, T (F.vert (i,j)) (z j) s

def entries (h : Aux F.next) : Tables F.next :=
  merge F.next (F.packet T) (fun i j e => F.l i j e (h i j e)) (fun i j e => F.r i j e (h i j e))

theorem evaluate (s : ℝ) :
    (∑ x : Profiles w, (∏ i, T i (x i) s) * F.amplitude x) =
      ∑ h : Aux F.next, value F.next (F.entries T h) s := by
  unfold amplitude
  rw [← (sections F.vert w).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have hP (x : ((i : A) → Group F.vert w i)) :
      (∏ i, T i ((sections F.vert w).symm x i) s) = ∏ i, F.packet T i (x i) s := by
    rw [prod_axes F.vert]
    unfold packet
    simp only [← sections_apply F.vert w, Equiv.apply_symm_apply]
  simp only [hP]
  simp_rw [expand_edges (U := fun i j e => Fin ((F.next i j e+1)^2)), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact merge_eq _ _ _ _ _

end Frame

section
variable (v : A × A ≃ I) (ch : B × Bool ≃ E) (w : Weights I E)

abbrev Paint := (q : Rect A B) → Cross.Crossing (primary v ch w q) (secondary v ch w q)

variable {v ch w} (D : Paint v ch w)
abbrev Pieces := (q : Rect A B) → Fin (D q).card

def mark (x : Profiles w) (q : Rect A B) (i : Fin (D q).card) : ℝ :=
  (D q).piece i
    ((x (v (q.1.1,q.2.1.1))).1 (v (q.1.2,q.2.1.2)) (ch (q.2.2,false)))
    ((x (v (q.1.1,q.2.1.2))).1 (v (q.1.2,q.2.1.1)) (ch (q.2.2,true)))
    ((x (v (q.1.2,q.2.1.2))).2 (v (q.1.1,q.2.1.1)) (ch (q.2.2,false)))
    ((x (v (q.1.2,q.2.1.1))).2 (v (q.1.1,q.2.1.2)) (ch (q.2.2,true)))

omit [DecidableEq I] [DecidableEq E] in
theorem match_eq (x : Profiles w) :
    (∏ i, ∏ j, ∏ e, if (x i).1 j e = (x j).2 i e then (1:ℝ) else 0) =
      ∑ s : Pieces D, ∏ q, mark D x q (s q) := by
  rw [prod_grid v ch, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  have eqn {m n} (d : Cross.Crossing m n) (a c : Cross.P m) (b f : Cross.P n) :
      (if a=c then (1:ℝ) else 0) * (if b=f then 1 else 0) = ∑ j, d.piece j a b c f := by
    rw [d.eqn]
    split_ifs <;> simp_all
  exact eqn (D q) _ _ _ _

variable (s : Pieces D)

def row : Frame w A B where
  vert := v
  next i k e := (D ((i,k),e)).r (s ((i,k),e))
  l i k e h p x :=
    ((D ((i,k),e)).row (s ((i,k),e))).some.left h p
      ((x e.1.1).1 (v (k,e.1.2)) (ch (e.2,false)))
      ((x e.1.2).1 (v (k,e.1.1)) (ch (e.2,true)))
  r i k e h p x :=
    ((D ((i,k),e)).row (s ((i,k),e))).some.right h p
      ((x e.1.2).2 (v (i,e.1.1)) (ch (e.2,false)))
      ((x e.1.1).2 (v (i,e.1.2)) (ch (e.2,true)))

def col : Frame w A B where
  vert := transpose v
  next j l e := (D (e.1,(j,l),e.2)).t (s (e.1,(j,l),e.2))
  l j l e h p x :=
    ((D (e.1,(j,l),e.2)).col (s (e.1,(j,l),e.2))).some.left h p
      ((x e.1.1).1 (v (e.1.2,l)) (ch (e.2,false)))
      ((x e.1.2).2 (v (e.1.1,l)) (ch (e.2,true)))
  r j l e h p x :=
    ((D (e.1,(j,l),e.2)).col (s (e.1,(j,l),e.2))).some.right h p
      ((x e.1.2).2 (v (e.1.1,j)) (ch (e.2,false)))
      ((x e.1.1).1 (v (e.1.2,j)) (ch (e.2,true)))

omit [DecidableEq A] [DecidableEq B] in
@[to_additive]
theorem prod_rows {M : Type} [CommMonoid M] (f : Rect A B → M) :
    (∏ q, f q) = ∏ i, ∏ k, ∏ p : Lane A B, f ((i,k),p) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]

omit [DecidableEq A] [DecidableEq B] in
@[to_additive]
theorem prod_cols {M : Type} [CommMonoid M] (f : Rect A B → M) :
    (∏ q, f q) = ∏ j, ∏ l, ∏ p : Lane A B, f (p.1,(j,l),p.2) := by
  rw [← flip.prod_comp, prod_rows]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem row_eq (x : Profiles w) :
    (row D s).amplitude x = ∏ q, mark D x q (s q) := by
  rw [prod_rows]
  unfold Frame.amplitude
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ =>
    Finset.prod_congr rfl fun p _ => ?_
  exact ((D ((i,k),p)).row (s ((i,k),p))).some.eqn _ _ _ _

omit [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem col_eq (x : Profiles w) :
    (col D s).amplitude x = ∏ q, mark D x q (s q) := by
  rw [prod_cols]
  unfold Frame.amplitude
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l _ =>
    Finset.prod_congr rfl fun p _ => ?_
  exact ((D (p.1,(j,l),p.2)).col (s (p.1,(j,l),p.2))).some.eqn _ _ _ _

omit [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem halves : energy (row D s).next + energy (col D s).next ≤ 2*energy w := by
  unfold energy
  change (∑ i, ∑ k, ∑ p, (D ((i,k),p)).r (s ((i,k),p))) +
    (∑ j, ∑ l, ∑ p : Lane A B, (D (p.1,(j,l),p.2)).t (s (p.1,(j,l),p.2))) ≤ _
  rw [← sum_rows (fun q => (D q).r (s q)), ← sum_cols (fun q => (D q).t (s q)),
    ← Finset.sum_add_distrib, sum_grid v ch, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (D i).bound (s i)

def take : Frame w A B := if energy (row D s).next ≤ energy w then row D s else col D s

omit [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem conserve : energy (take D s).next ≤ energy w := by
  have hx := halves D s
  unfold take
  split_ifs <;> omega

omit [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem take_eq (x : Profiles w) :
    (take D s).amplitude x = ∏ q, mark D x q (s q) := by
  unfold take
  split_ifs
  · exact row_eq D s x
  · exact col_eq D s x

/-- All terms make their own choice of axis. The network value is preserved. -/
theorem reduce (T : Tables w) :
    value w T = fun x => ∑ y : Pieces D, ∑ z : Aux (take D y).next,
      value (take D y).next ((take D y).entries T z) x := by
  funext x
  simp_rw [← Frame.evaluate, take_eq]
  rw [Finset.sum_comm]
  unfold value
  simp_rw [match_eq D, Finset.mul_sum]

end

end Thirteen.Clique
