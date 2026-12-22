module

public import Thirteen.Contraction.Scheme

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open scoped BigOperators
section


open Contraction

theorem vol_embed {O U G : Type} [Fintype O] [Fintype U] [DecidableEq G]
    (e : O ↪ U) (p : U → G) (g : G) : vol (p ∘ e) g ≤ vol p g := by
  classical
  unfold vol
  refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
  intro v hv
  simpa using hv

variable {Q m b : ℕ} (j : Fin Q) (g : Fin m)

def fieldAt (s : Bool) (a : Labels Q m) := if s then a.1 j else a.2 j

private def swapSlot (h : Fin m) : Slot Q m b ≃ Slot Q m b :=
  let u := Equiv.arrowCongr (Equiv.refl (Fin Q)) (Equiv.swap g h)
  ((Equiv.refl (Fin b)).prodCongr (u.prodCongr u)).prodCongr (Equiv.refl _)

private theorem swapSlot_field (h : Fin m) (s : Bool) (v : Slot Q m b) :
    fieldAt j s (actual (swapSlot g h v)) = Equiv.swap g h (fieldAt j s (actual v)) := by
  cases s <;> by_cases hj : j ∈ v.2 <;> simp [fieldAt,actual,orient,swapSlot,hj]

theorem slot_count (s : Bool) :
    vol (fun v : Slot Q m b => fieldAt j s (actual v)) g * m =
      Fintype.card (Box Q m b)*2^Q := by
  let p (v : Slot Q m b) := fieldAt j s (actual v)
  have hh (h : Fin m) : vol p h = vol p g := by
    rw [vol, vol, Finset.card_filter, Finset.card_filter]
    apply Fintype.sum_equiv (swapSlot g h)
    intro v
    simp [p,swapSlot_field,Equiv.swap_apply_eq_iff]
  have e := vol_sum p
  simpa [hh,mul_comm] using e

variable {B F : Type} [Fintype F] {I : F → Finset B} (L : Layout I Q m b)

theorem side_count (s : Bool) :
    vol (fun o => fieldAt j s (actual (L.place o))) g * m ≤
      Fintype.card (Box Q m b)*2^Q :=
  (Nat.mul_le_mul_right _ (vol_embed L.place (fun v => fieldAt j s (actual v)) g)).trans_eq
    (slot_count j g s)

theorem owner_count :
    vol (fun o : Occ I => owner L j o.1) g * m ≤ Fintype.card (Box Q m b)*2^Q := by
  simpa [L.labels,fieldAt,owner,idF] using side_count j g L false

theorem source_count :
    vol (fun o : Occ I => part L j (idV I o)) g * m ≤ Fintype.card (Box Q m b)*2^Q := by
  simpa [L.labels,fieldAt,part] using side_count j g L true

theorem capacity (r : Box Q m b) : vol (fun o => (L.place o).1) r ≤ 2^Q := by
  apply (vol_embed L.place Prod.fst r).trans_eq
  rw [vol,Finset.card_filter,Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel]

end
end Thirteen.Recurse
