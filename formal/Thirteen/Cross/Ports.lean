module

public import Thirteen.Cross.Pair
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

open Multiset
variable {A R : Type} [DecidableEq A] [CommRing R]

/-- Internal pair weight F and cross pair weight G. -/
def joint (F G : A → A → R) : A ⊕ A → A ⊕ A → R
  | .inl a, .inl b => F a b
  | .inr a, .inr b => F a b
  | .inl a, .inr b => G a b
  | .inr b, .inl a => G a b

omit [DecidableEq A] [CommRing R] in
theorem joint_symm {F : A → A → R} (h : ∀ a b, F a b = F b a) (G : A → A → R)
    (x y : A ⊕ A) : joint F G x y = joint F G y x := by
  cases x <;> cases y <;> first | rfl | exact h _ _

def together (a b : Multiset A) : Multiset (A ⊕ A) := a.map Sum.inl + b.map Sum.inr

/-- Additional ports can pair only with right-hand objects. -/
def wired (F G : A → A → R) (Y : ℕ → A → R) : (A ⊕ A) ⊕ ℕ → (A ⊕ A) ⊕ ℕ → R
  | .inl a, .inl b => joint F G a b
  | .inr k, .inl (.inr b) => Y k b
  | .inl (.inr b), .inr k => Y k b
  | _, _ => 0

omit [DecidableEq A] in
theorem wired_symm {F : A → A → R} (h : ∀ a b, F a b = F b a) (G : A → A → R)
    (Y : ℕ → A → R) (x y : (A ⊕ A) ⊕ ℕ) :
    wired F G Y x y = wired F G Y y x := by
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> first | rfl | exact h _ _

def portSum (F G : A → A → R) (Y : ℕ → A → R)
    (a b : Multiset A) (p : Multiset ℕ) : R :=
  matchSum (wired F G Y) ((together a b).map Sum.inl + p.map Sum.inr)

variable (F G : A → A → R) (Y : ℕ → A → R) (hF : ∀ a b, F a b = F b a)
include hF

theorem port_empty (a b : Multiset A) :
    portSum F G Y a b 0 = matchSum (joint F G) (together a b) := by
  rw [portSum, Multiset.map_zero, add_zero, match_map _ (wired_symm hF G Y)]
  rfl

theorem port_grow (a b : Multiset A) (p : Multiset ℕ) (k : ℕ) :
    portSum F G Y a b (k ::ₘ p) =
      pick b (fun y u => Y k y * portSum F G Y a u p) := by
  unfold portSum
  rw [Multiset.map_cons, Multiset.add_cons, match_cons _ (wired_symm hF G Y),
      pick_append, pick_map, pick_map]
  simp only [together, pick_append, pick_map, wired, zero_mul, pick_null, zero_add, add_zero]

theorem left_grow (a b : Multiset A) (p : Multiset ℕ) (x : A) :
    portSum F G Y (x ::ₘ a) b p =
      pick a (fun z u => F x z * portSum F G Y u b p) +
      pick b (fun y u => G x y * portSum F G Y a u p) := by
  unfold portSum together
  rw [Multiset.map_cons, Multiset.cons_add, Multiset.map_cons, Multiset.cons_add,
      match_cons _ (wired_symm hF G Y), pick_append, pick_map, pick_map]
  simp only [pick_append, pick_map, wired, joint, zero_mul, pick_null, add_zero]

theorem left_modes {B : Type} [Fintype B] (q : B → ℕ) (W : B → A → R)
    (hG : ∀ x y, G x y = ∑ k, W k x * Y (q k) y)
    (a b : Multiset A) (p : Multiset ℕ) (x : A) :
    portSum F G Y (x ::ₘ a) b p =
      pick a (fun z u => F x z * portSum F G Y u b p) +
      ∑ k, W k x * portSum F G Y a b (q k ::ₘ p) := by
  rw [left_grow F G Y hF]
  simp_rw [hG, Finset.sum_mul, mul_assoc]
  rw [pick_sum]
  simp_rw [pick_mul, ← port_grow F G Y hF]

theorem match_dvd (d : R) (hG : ∀ x y, G x y = G y x)
    (h : ∀ x y, d ∣ F x y - G x y) (s : Multiset A) :
    d ∣ matchSum F s - matchSum G s := by
  let π := Ideal.Quotient.mk (Ideal.span {d})
  have he : (fun x y => π (F x y)) = (fun x y => π (G x y)) := by
    funext x y
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h _ _))
  have hm : π (matchSum F s) = π (matchSum G s) := by
    rw [match_hom F hF, match_hom G hG, he]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hm)

end Thirteen.Cross
