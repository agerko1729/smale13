module

public import Thirteen.Recurse.Budget
public import Thirteen.Recurse.Layer
public import Thirteen.Recurse.Size
public import Thirteen.Recurse.Parameters

@[expose] public section

noncomputable section
namespace Thirteen.Recurse

open scoped BigOperators
open Contraction Alphabet

theorem can_step {Z : ℝ → Prop} {x h r n J : ℕ}
    (hx : 10 ≤ x) (hK : 100*Q x ≤ h) (hn : 2^h ≤ n) (hu : n*x ≤ 2^(6*h))
    (hj : J*2^(h-x) ≤ n) (hbox : 2*2^(Q x) ≤ J) (hr : r < x)
    (ih : Can Z x r (n/2) J) : Can Z x (r+1) n J := by
  intro V U F _ _ _ _ _ _ p I A hs ha c d hz
  obtain ⟨b,E,L,S,hB,hG,hcost⟩ := prepare hx hK hn hu hj hs
  let M := n*R x
  let q := n / D x
  let X := Index I x (Q x) 64 b E M q
  obtain ⟨_,_,hd,ht,hq,_⟩ := params_pos (show 0 < x by omega)
  have hX : Fintype.card X = Alphabet.count I (Tag (Q x) 64 b E) x (Q x) 64 M q :=
    index_card ..
  have instX : Nonempty X := Fintype.card_pos_iff.mp (by
    rw [hX]
    unfold Alphabet.count
    have := low_pos (Occ I) (64*2^x) q
    have : 0 < Fintype.card (Fin 64 → Label x → Tag (Q x) 64 b E) := Fintype.card_pos
    positivity)
  have hM : Fintype.card (Occ I) * R x ≤ M :=
    Nat.mul_le_mul_right _ ((occ_card I).trans_le hs.total)
  have hQ : M < Q x*(q+1) := by
    calc
      _ < (D x*(q+1))*R x := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ hd) ht
      _ = _ := by unfold Q; ring
  obtain ⟨k,hk⟩ := layer p S L A c d hM hQ ha
  rw [hk]
  refine join (U := X) hr (by rwa [hX]) k (subtree p S L A c d) ?_
  intro u g
  let j := u.1
  let e := u.2.1.val
  let v : ℝ := u.2.2.1.val
  let a := u.2.2.2
  refine ih (childPack p L j g) (scopes L j g) (child p S L j A e v a g)
    (child_small L j g hs hbox hB (hG j g))
    (child_local p S L j A e v a g) (liftC c ∘ Subtype.val) (liftD d ∘ Subtype.val) ?_
  intro z
  rw [slope_expand,lift_slope]
  exact hz _

theorem can_iterate (Z : ℝ → Prop) {x h J : ℕ} (hx : 10 ≤ x) (hK : 100*Q x ≤ h)
    (hbox : 2*2^(Q x) ≤ J) {r n : ℕ} (hr : r ≤ x)
    (hn : 2^(h+r) ≤ n) (hu : n*x ≤ 2^(6*h)) (hj : J*2^(h-x+r) ≤ n) :
    Can Z x r n J := by
  induction r generalizing n with
  | zero => exact can_zero Z x n J
  | succ r ih =>
    have hn' : 2^(h+r) ≤ n/2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      rwa [← pow_succ,add_assoc]
    have hj' : J*2^(h-x+r) ≤ n/2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      rwa [mul_assoc,← pow_succ,add_assoc]
    have hh : Can Z x r (n/2) J := ih (by omega) hn' ((Nat.mul_le_mul_right _ (Nat.div_le_self n 2)).trans hu) hj'
    refine @can_step Z x h r n J hx hK ?_ hu ?_ hbox (by omega) @hh
    · exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hn
    · exact (Nat.mul_le_mul_left J (Nat.pow_le_pow_right (by decide)
        (Nat.le_add_right _ _))).trans hj

end Thirteen.Recurse
