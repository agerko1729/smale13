module

public import Thirteen.Cross.Size
public import Thirteen.Cross.Values

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

open Multiset
variable {A : Type} [DecidableEq A]

/-- The diagonal pairing is positive on identical lists of positive-weight objects. -/
def diag (v : A → ℕ) (x y : A) : ℝ := if x=y then v x else 0

def mass (v : A → ℕ) (s t : Multiset A) : ℝ :=
  matchSum (joint (fun _ _ => 0) (diag v)) (together s t)

theorem mass_cons (v : A → ℕ) (x : A) (s t : Multiset A) :
    mass v (x ::ₘ s) t = pick t (fun y u => diag v x y * mass v s u) := by
  unfold mass together
  rw [map_cons, cons_add, match_cons _ (joint_symm (fun _ _ => rfl) _),
    pick_append, pick_map, pick_map]
  simp only [joint, zero_mul, pick_null, zero_add]

@[simp] theorem mass_zero (v : A → ℕ) : mass v 0 0 = 1 := by simp [mass, together]

theorem mass_empty (v : A → ℕ) (x : A) (s : Multiset A) :
    mass v 0 (x ::ₘ s) = 0 := by
  unfold mass together
  rw [map_zero, zero_add, map_cons, match_cons _ (joint_symm (fun _ _ => rfl) _), pick_map]
  simp only [joint, zero_mul, pick_null]

theorem mass_ne (v : A → ℕ) (s t : Multiset A) (h : s ≠ t) : mass v s t = 0 := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    induction t using Multiset.induction_on with
    | empty => exact (h rfl).elim
    | cons x t _ => exact mass_empty _ _ _
  | cons x s ih =>
    rw [mass_cons]
    apply pick_mem _ _ (fun x : ℝ => x = 0) rfl (by simp)
    intro y u hu
    by_cases he : x = y
    · rw [ih u (fun e => h (by rw [he, e, hu])), mul_zero]
    · simp [diag, he]

theorem mass_pos (v : A → ℕ) (s : Multiset A) (h : ∀ x ∈ s, 0 < v x) :
    0 < mass v s s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hs := ih (fun y hy => h y (by simp [hy]))
    have hx : 0 < diag v x x := by simpa [diag] using h x (by simp)
    rw [mass_cons, pick_cons]
    apply add_pos_of_pos_of_nonneg (mul_pos hx hs)
    apply pick_mem _ _ (fun x : ℝ => 0 ≤ x) le_rfl (fun _ _ => add_nonneg)
    intro y u hu
    by_cases he : x = y
    · subst y
      rw [hu]
      exact (mul_pos hx hs).le
    · simp [diag, he]

theorem mass_together (v : A → ℕ) (a b c d : Multiset A) :
    mass (Sum.elim v v) (together a b) (together c d) = mass v a c * mass v b d := by
  unfold together
  induction a using Multiset.induction_on generalizing c with
  | empty =>
    simp only [map_zero, zero_add]
    induction b using Multiset.induction_on generalizing d with
    | empty =>
      induction c using Multiset.induction_on with
      | empty =>
        induction d using Multiset.induction_on with
        | empty => simp
        | cons x s _ => simp [mass_empty]
      | cons x s _ => simp [mass_empty]
    | cons x s ih =>
      rw [map_cons, mass_cons, mass_cons, pick_append, pick_map, pick_map]
      simp only [diag, Sum.inr.injEq, Sum.elim_inr, Sum.inr_ne_inl, ite_false,
        zero_mul, pick_null, zero_add, ih]
      rw [← pick_mul]
      exact pick_congr _ fun _ _ _ => by rw [mul_left_comm]
  | cons x s ih =>
    rw [map_cons, cons_add, mass_cons, mass_cons, pick_append, pick_map, pick_map]
    simp only [diag, Sum.inl.injEq, Sum.elim_inl, Sum.inl_ne_inr, ite_false,
      zero_mul, pick_null, add_zero, ih]
    rw [mul_comm, ← pick_mul]
    exact pick_congr _ fun _ _ _ => by ac_rfl

open Polynomial
abbrev Mode := ℕ ⊕ ℕ

def energy : Mode → ℕ := Sum.elim id id

def line (p q : ℕ) : RingP := if p=q then C (p:ℝ) * X^p else 0

def bridge (p q : ℕ) : RingP := X^p * R p q

def horizontal : Mode → Mode → RingP
  | .inl p, .inr q | .inr q, .inl p => reflect (p+q) (bridge p q)
  | _, _ => 0

def vertical : Mode → Mode → RingP
  | .inl p, .inr q | .inr q, .inl p => bridge p q
  | .inl p, .inl q | .inr p, .inr q => line p q

def weight : Mode ⊕ Mode → Mode ⊕ Mode → RingP :=
  joint horizontal vertical

def gauge : Mode ⊕ Mode → ℕ := Sum.elim energy energy

def flip : Mode ⊕ Mode → Mode ⊕ Mode
  | .inl (.inr m) => .inr (.inr m)
  | .inr (.inr m) => .inl (.inr m)
  | x => x

theorem horizontal_symm (x y : Mode) : horizontal x y = horizontal y x := by
  cases x <;> cases y <;> rfl

theorem weight_symm (x y : Mode ⊕ Mode) : weight x y = weight y x :=
  joint_symm horizontal_symm vertical x y

theorem line_symm (p q : ℕ) : line p q = line q p := by
  by_cases h : p=q
  · rw [h]
  · simp [line,h, Ne.symm h]

theorem line_degree (p q : ℕ) : (line p q).natDegree ≤ p+q := by
  unfold line
  split
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

theorem bridge_degree (p q : ℕ) : (bridge p q).natDegree ≤ p+q :=
  natDegree_mul_le.trans (add_le_add (by simp) (R_degree _ _))

theorem line_reflect (p q : ℕ) : reflect (p+q) (line p q) = line p q := by
  by_cases h : p=q
  · subst q
    rw [line, ite_eq_left rfl, reflect_C_mul_X_pow, revAt_le (by omega : p ≤ p+p)]
    simp
  · simp [line, h]

theorem bridge_reverse_degree (p q : ℕ) :
    (reflect (p+q) (bridge p q)).natDegree ≤ p+q :=
  natDegree_reflect_le.trans (max_le le_rfl (bridge_degree p q))

theorem weight_bound (x y : Mode ⊕ Mode) :
    (weight x y).natDegree ≤ gauge x + gauge y := by
  rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
    simp only [gauge, energy, Sum.elim_inl, Sum.elim_inr, id_eq,
      weight, joint, horizontal, vertical] <;>
    (try simp only [natDegree_zero, Nat.zero_le, line_degree, bridge_degree,
      bridge_reverse_degree]) <;>
    simp only [add_comm x y, line_degree, bridge_degree, bridge_reverse_degree]

theorem weight_flip (x y : Mode ⊕ Mode) :
    reflect (gauge x + gauge y) (weight x y) = weight (flip x) (flip y) := by
  rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
    simp only [gauge, energy, Sum.elim_inl, Sum.elim_inr, id_eq,
      weight, joint, horizontal, vertical, flip, reflect_zero] <;>
    simp only [add_comm y x, line_symm y x, line_reflect, reflect_reflect]

theorem bridge_one (p q : ℕ) : (bridge p q).eval 1 = 0 := by simp [bridge, R_one]
theorem bridge_back (p q : ℕ) : (reflect (p+q) (bridge p q)).eval 1 = 0 := by
  let : Invertible (1:ℝ) := invertibleOne
  simpa [bridge_one] using
    eval₂_reflect_mul_pow (RingHom.id ℝ) (1:ℝ) (p+q) (bridge p q) (bridge_degree _ _)

theorem weight_eval : (fun x y => (weight x y).eval 1) =
    joint (fun _ _ => 0) (diag energy) := by
  funext x y
  rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
    by_cases H : x=y <;>
    simp [weight, joint, horizontal, vertical, bridge_one, bridge_back, diag, energy, line,
      H, eq_comm (a := y)]

def lbl {m n : ℕ} (a : P m) (b : P n) : Multiset Mode := together a.parts b.parts

def corner {m n : ℕ} (a : P m) (b : P n) (c : P m) (d : P n) : Multiset (Mode ⊕ Mode) :=
  together (lbl a b) (lbl c d)

def numerator {m n : ℕ} (a : P m) (b : P n) (c : P m) (d : P n) : RingP :=
  matchSum weight (corner a b c d)

def normLabel {m : ℕ} (a : P m) : ℝ := mass id a.parts a.parts
theorem normLabel_pos {m : ℕ} (a : P m) : 0 < normLabel a :=
  mass_pos _ _ (fun _ h => a.parts_pos h)

variable {m n : ℕ} (a : P m) (b : P n) (c : P m) (d : P n)

theorem corner_size : ((corner a b c d).map gauge).sum = 2*(m+n) := by
  simp [corner, lbl, together, Multiset.map_add, Multiset.map_map, Function.comp_def,
    gauge, energy, a.parts_sum, b.parts_sum, c.parts_sum, d.parts_sum, two_mul]

theorem corner_flip : (corner a b c d).map flip = corner a d c b := by
  simp only [corner, lbl, together, Multiset.map_add, Multiset.map_map,
    Function.comp_def, flip]
  ac_rfl

theorem numerator_bound : (numerator a b c d).natDegree ≤ 2*(m+n) :=
  (match_bound gauge weight weight_symm weight_bound _).trans_eq (corner_size _ _ _ _)

theorem numerator_flip :
    Polynomial.reflect (2*(m+n)) (numerator a b c d) = numerator a d c b := by
  rw [numerator, ← corner_size a b c d, match_reflect gauge weight flip weight_symm
    weight_bound weight_flip, corner_flip]
  rfl

theorem numerator_one : (numerator a b c d).eval 1 =
    if a=c ∧ b=d then normLabel a * normLabel b else 0 := by
  change evalRingHom (1:ℝ) (matchSum weight _) = _
  rw [match_hom weight weight_symm]
  change matchSum (fun x y => (weight x y).eval 1) _ = _
  rw [weight_eval]
  change mass (Sum.elim id id) (together a.parts b.parts) (together c.parts d.parts) = _
  rw [mass_together]
  by_cases ha : a=c
  · by_cases hb : b=d
    · subst c; subst d; simp [normLabel]
    · simp [hb, mass_ne id b.parts d.parts (fun h => hb (Nat.Partition.ext h))]
  · simp [ha, mass_ne id a.parts c.parts (fun h => ha (Nat.Partition.ext h))]

end Thirteen.Cross
