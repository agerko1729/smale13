module

public import Thirteen.Cross.Type
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

section
open Multiset
variable {A B M : Type} [DecidableEq A] [DecidableEq B] [AddCommMonoid M]

/-- Sum over a marked object, retaining the multiset of other objects. -/
def pick (S : Multiset A) (f : A → Multiset A → M) : M :=
  (S.map fun x => f x (S.erase x)).sum

@[simp] theorem pick_zero (f : A → Multiset A → M) : pick 0 f = 0 := by simp [pick]

theorem pick_congr (S : Multiset A) {f g : A → Multiset A → M}
    (h : ∀ x T, x ::ₘ T = S → f x T = g x T) : pick S f = pick S g := by
  unfold pick
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x hx
  exact h _ _ (Multiset.cons_erase hx)

theorem pick_cons (x : A) (S : Multiset A) (f : A → Multiset A → M) :
    pick (x ::ₘ S) f = f x S + pick S (fun y T => f y (x ::ₘ T)) := by
  simp only [pick, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  apply congrArg (fun t : Multiset M => f x S + t.sum)
  apply Multiset.map_congr rfl
  intro y hy
  rw [Multiset.erase_cons_tail_of_mem hy]

@[simp] theorem pick_null (S : Multiset A) : pick S (fun _ _ => (0 : M)) = 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => rw [pick_cons, ih, add_zero]

theorem pick_plus (S : Multiset A) (f g : A → Multiset A → M) :
    pick S (fun x T => f x T + g x T) = pick S f + pick S g := by
  simp [pick, Multiset.sum_map_add]

theorem pick_swap (S : Multiset A) (f : A → A → Multiset A → M) :
    pick S (fun x T => pick T (fun y U => f x y U)) =
      pick S (fun y T => pick T (fun x U => f x y U)) := by
  induction S using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a S ih =>
    simp only [pick_cons, pick_plus]
    rw [ih (fun x y U => f x y (a ::ₘ U))]
    rw [add_left_comm]

theorem pick_append (S T : Multiset A) (f : A → Multiset A → M) :
    pick (S + T) f = pick S (fun x U => f x (U+T)) + pick T (fun x U => f x (S+U)) := by
  induction S using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a S ih => simp [pick_cons, ih, add_assoc]

theorem pick_map (S : Multiset A) (v : A → B) (f : B → Multiset B → M) :
    pick (S.map v) f = pick S (fun x T => f (v x) (T.map v)) := by
  induction S using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a S ih => simp [pick_cons, ih]

theorem pick_mem (S : Multiset A) (f : A → Multiset A → M) (p : M → Prop)
    (h0 : p 0) (ha : ∀ x y, p x → p y → p (x+y))
    (h : ∀ x T, x ::ₘ T = S → p (f x T)) : p (pick S f) := by
  induction S using Multiset.induction_on generalizing f with
  | empty => simpa
  | cons a S ih =>
    rw [pick_cons]
    apply ha _ _ (h a S rfl)
    exact ih _ (fun x U hx => h _ _ (by rw [Multiset.cons_swap, hx]))

variable {R S : Type} [CommRing R]

theorem pick_mul (t : Multiset A) (c : R) (f : A → Multiset A → R) :
    pick t (fun x u => c * f x u) = c * pick t f := by
  induction t using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a s ih => simp [pick_cons, ih, mul_add]

theorem pick_sum (t : Multiset A) [Fintype S] (f : S → A → Multiset A → R) :
    pick t (fun x u => ∑ y, f y x u) = ∑ y, pick t (f y) := by
  induction t using Multiset.induction_on generalizing f with
  | empty => simp
  | cons a s ih => simp [pick_cons, ih, Finset.sum_add_distrib]

theorem pick_apply [AddCommMonoid S] (F : M → S) (hz : F 0 = 0)
    (ha : ∀ x y, F (x+y) = F x + F y)
    (t : Multiset A) (f : A → Multiset A → M) :
    F (pick t f) = pick t (fun x u => F (f x u)) := by
  induction t using Multiset.induction_on generalizing f with
  | empty => simp [hz]
  | cons a s ih => simp [pick_cons, ha, ih]

end

section
open Multiset
variable {A R : Type} [DecidableEq A] [CommRing R]

/-- The polynomial sum over pairings of distinct copies of the listed objects. -/
def matchSum (K : A → A → R) (s : Multiset A) : R :=
    if h : s = 0 then 1 else
      let x := (Multiset.exists_mem_of_ne_zero h).choose
      ((s.erase x).map fun y => K x y * matchSum K ((s.erase x).erase y)).sum
termination_by s.card
decreasing_by
  exact lt_of_le_of_lt Multiset.card_erase_le
    (Multiset.card_erase_lt_of_mem (Multiset.exists_mem_of_ne_zero h).choose_spec)

@[simp] theorem match_zero (K : A → A → R) : matchSum K 0 = 1 := by
  rw [matchSum, dite_eq_left rfl]

theorem match_choose (K : A → A → R) (s : Multiset A) (h : s ≠ 0) :
    ∃ x t, x ::ₘ t = s ∧ matchSum K s = pick t (fun y u => K x y * matchSum K u) := by
  let x := (Multiset.exists_mem_of_ne_zero h).choose
  refine ⟨x, s.erase x, Multiset.cons_erase (Multiset.exists_mem_of_ne_zero h).choose_spec,
    ?_⟩
  rw [matchSum, dite_eq_right h]
  rfl

variable (K : A → A → R) (hk : ∀ x y, K x y = K y x)
include hk

theorem match_cons (x : A) (s : Multiset A) :
    matchSum K (x ::ₘ s) = pick s (fun y u => K x y * matchSum K u) := by
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing s x with
  | h n ih =>
    obtain ⟨a,t,heq,hmat⟩ := match_choose K (x ::ₘ s) (by simp)
    rw [hmat]
    by_cases h : a = x
    · subst a
      have : t=s := by simpa using heq
      rw [this]
    · have ha : a ∈ s := by
        have : a ∈ x ::ₘ s := by rw [← heq]; simp
        simpa [h] using this
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
      have ht : t = x ::ₘ r := by
        rw [Multiset.cons_swap x a] at heq
        simpa using heq
      subst t
      have step (a x : A) :
          pick (x ::ₘ r) (fun y u => K a y * matchSum K u) =
            K a x * matchSum K r +
              pick r (fun b u => pick u (fun c v => K a b * K x c * matchSum K v)) := by
        rw [pick_cons]
        apply congrArg (K a x * matchSum K r + ·)
        apply pick_congr
        intro b u hu
        have hu' : u.card < n := by rw [← he, ← hu, card_cons, card_cons]; omega
        rw [ih u.card hu' x u rfl, ← pick_mul]
        simp only [mul_assoc]
      rw [step, step, hk a x, pick_swap]
      simp only [mul_comm (K a _) (K x _)]

omit hk [DecidableEq A] in
theorem match_induct (p : Multiset A → Prop) (hz : p 0)
    (h : ∀ x s, (∀ y u, y ::ₘ u = s → p u) → p (x ::ₘ s))
    (s : Multiset A) : p s := by
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    induction s using Multiset.induction_on with
    | empty => exact hz
    | cons a s _ =>
      refine h _ _ fun b u hu => ih u.card ?_ u rfl
      rw [← he, ← hu, card_cons, card_cons]
      omega

theorem match_hom {B : Type} [CommRing B] (f : R →+* B)
    (s : Multiset A) :
    f (matchSum K s) = matchSum (fun x y => f (K x y)) s := by
  induction s using match_induct with
  | hz => simp
  | h x s ih =>
    rw [match_cons K hk, match_cons _ (fun x y => congrArg f (hk x y)),
      pick_apply f (map_zero f) (map_add f)]
    exact pick_congr _ fun _ _ hs => by rw [map_mul, ih _ _ hs]

omit hk in
theorem match_bound (v : A → ℕ) (F : A → A → Polynomial ℝ)
    (hs : ∀ x y, F x y = F y x)
    (hf : ∀ x y, (F x y).natDegree ≤ v x + v y) (s : Multiset A) :
    (matchSum F s).natDegree ≤ (s.map v).sum := by
  induction s using match_induct with
  | hz => simp
  | h x s ih =>
    rw [match_cons F hs]
    apply pick_mem _ _ (fun p : Polynomial ℝ => p.natDegree ≤ ((x ::ₘ s).map v).sum)
    · simp
    · intro a b ha hb
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)
    · intro y u hu
      exact Polynomial.natDegree_mul_le.trans ((add_le_add (hf _ _) (ih _ _ hu)).trans_eq
        (by simp [← hu, add_assoc]))

omit hk in
theorem match_reflect (v : A → ℕ) (F : A → A → Polynomial ℝ) (J : A → A)
    (hs : ∀ x y, F x y = F y x)
    (hf : ∀ x y, (F x y).natDegree ≤ v x + v y)
    (hr : ∀ x y, Polynomial.reflect (v x + v y) (F x y) = F (J x) (J y))
    (s : Multiset A) :
    Polynomial.reflect (s.map v).sum (matchSum F s) = matchSum F (s.map J) := by
  induction s using match_induct with
  | hz => simp
  | h x s ih =>
    rw [match_cons F hs, Multiset.map_cons J, match_cons F hs, pick_map,
        pick_apply _ (by simp) (fun a b => Polynomial.reflect_add a b _)]
    apply pick_congr
    intro y u hu
    have hw : ((x ::ₘ s).map v).sum = v x + v y + (u.map v).sum := by
      simp [← hu, add_assoc]
    rw [hw, Polynomial.reflect_mul _ _ (hf x y) (match_bound v F hs hf u),
        hr, ih y u hu]

omit hk in
theorem match_map {B : Type} [DecidableEq B] (F : B → B → R)
    (hs : ∀ x y, F x y = F y x) (v : A → B) (t : Multiset A) :
    matchSum F (t.map v) = matchSum (fun x y => F (v x) (v y)) t := by
  induction t using match_induct with
  | hz => simp
  | h x t ih =>
    rw [Multiset.map_cons, match_cons F hs, pick_map,
      match_cons _ (fun x y => hs (v x) (v y))]
    exact pick_congr _ fun _ _ hx => by rw [ih _ _ hx]

end
end Thirteen.Cross
