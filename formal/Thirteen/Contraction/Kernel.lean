module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Thirteen.Boolean
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Contraction.Walsh
open scoped BigOperators

variable {X : Type} [DecidableEq X]



def delta (s t : Finset X) : ℝ := 2 * (t.card : ℝ) - s.card

def moment (s : Finset X) (k : ℕ) : ℝ := ∑ t ∈ s.powerset, delta s t ^ k

theorem extend_moment (s : Finset X) (i : X) (h : i ∉ s) (k : ℕ) :
    moment (insert i s) k =
       ∑ t ∈ s.powerset, ((delta s t - 1)^k + (delta s t + 1)^k) := by
  unfold moment
  rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hi : i ∉ t := Finset.notMem_mono (Finset.mem_powerset.mp ht) h
  simp only [delta, Finset.card_insert_of_notMem h, Finset.card_insert_of_notMem hi,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Exact second and fourth moments of the unnormalized sign sum. -/
theorem moments (s : Finset X) :
    moment s 2 = (2 : ℝ)^s.card * s.card ∧
    moment s 4 = (2 : ℝ)^s.card * (3*(s.card : ℝ)^2 - 2*s.card) := by
  induction s using Finset.induction_on with
  | empty => simp [moment, delta]
  | @insert i s h ih =>
    have two (y : ℝ) : (y-1)^2 + (y+1)^2 = 2*y^2 + 2 := by ring
    have four (y : ℝ) : (y-1)^4 + (y+1)^4 = 2*y^4 + 12*y^2 + 2 := by ring
    constructor
    · rw [extend_moment s i h 2]
      simp_rw [two]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change 2 * moment s 2 + _ = _
      rw [ih.1]
      simp [h, pow_succ]
      ring
    · rw [extend_moment s i h 4]
      simp_rw [four]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change 2 * moment s 4 + 12 * moment s 2 + _ = _
      rw [ih.1, ih.2]
      simp [h, pow_succ]
      ring



def central (Q R : ℕ) : Finset ℕ :=
  Finset.Icc ((Q+1-R)/2) ((Q+1-R)/2 + R)

theorem central_card (Q R : ℕ) : (central Q R).card = R+1 := by
  simp only [central, Nat.card_Icc]
  omega

def exceptional (Q R : ℕ) : Finset (Finset (Fin Q)) :=
  Finset.univ.filter (fun u => u.card ∉ central Q R)

theorem tail (Q R : ℕ) : (exceptional Q R).card * R^4 ≤ 3 * Q^2 * 2^Q := by
  let s : Finset (Fin Q) := Finset.univ
  have hc : s.card = Q := by simp [s]
  have point (e : Finset (Fin Q)) (he : e ∈ exceptional Q R) :
      (R : ℝ)^4 ≤ delta s e ^ 4 := by
    have hv := (Finset.mem_filter.mp he).2
    simp only [central, Finset.mem_Icc] at hv
    have he' : 2 * e.card + R ≤ Q ∨ Q + R ≤ 2 * e.card := by omega
    rcases he' with hh | hh
    · have h : 2 * (e.card : ℝ) + R ≤ Q := by exact_mod_cast hh
      have hl : (R : ℝ) ≤ -delta s e := by unfold delta; rw [hc]; linarith
      calc
        _ ≤ (-delta s e)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl _
        _ = _ := by ring
    · have h : (Q : ℝ) + R ≤ 2 * e.card := by exact_mod_cast hh
      have hl : (R : ℝ) ≤ delta s e := by unfold delta; rw [hc]; linarith
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl _
  have h : ((exceptional Q R).card : ℝ) * (R : ℝ)^4 ≤ 3 * (Q : ℝ)^2 * 2^Q := by
    calc
      _ = ∑ _ ∈ exceptional Q R, (R : ℝ)^4 := by simp
      _ ≤ ∑ e ∈ exceptional Q R, delta s e^4 := Finset.sum_le_sum point
      _ ≤ moment s 4 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun e _ => Finset.mem_powerset.mpr (Finset.subset_univ e)
        · intros; positivity
      _ ≤ _ := by
        rw [(moments s).2, hc]
        have hq : (0 : ℝ) ≤ (2 : ℝ)^Q * Q := by positivity
        nlinarith only [hq]
  exact_mod_cast h

section
variable [Fintype X]

def mask (a e : Finset X) : ℝ := if a ⊆ e then 1 else 0

def shifted (s : Finset ℕ) (n : ℕ) : ℝ := ∏ j ∈ s, ((n : ℝ) - j)

theorem mask_card (a e : Finset X) :
    mask a e * e.card = ∑ i : X, mask (insert i a) e := by
  unfold mask
  simp only [Finset.insert_subset_iff]
  by_cases h : a ⊆ e
  · simp [h, Finset.sum_ite_mem]
  · simp [h]

theorem sign_cancel (d : X → ℝ) (a : Finset X) (i : X) (hi : i ∉ a) (hd : d i = -1) :
    ∑ e : Finset X, mask a e * ∏ j ∈ e, d j = 0 := by
  have ha (e : Finset X) : mask a (insert i e) = mask a e := by
    have he : a ⊆ insert i e ↔ a ⊆ e := by
      constructor
      · intro h j hj
        rcases Finset.mem_insert.mp (h hj) with rfl | h'
        · contradiction
        · exact h'
      · intro h; exact h.trans (Finset.subset_insert _ _)
    simp only [mask, he]
  let s : Finset X := Finset.univ.erase i
  have hs : insert i s = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have his : i ∉ s := by simp [s]
  rw [← Finset.powerset_univ, ← hs, Finset.sum_powerset_insert his, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro e he
  have hie : i ∉ e := Finset.notMem_mono (Finset.mem_powerset.mp he) his
  rw [ha, Finset.prod_insert hie, hd]
  ring

/-- A product of cardinality-linear factors cannot detect arbitrarily high Walsh frequencies. -/
theorem low_cancel (d : X → ℝ) (neg : Finset X) (hneg : ∀ i ∈ neg, d i = -1)
    (s : Finset ℕ) (a : Finset X) (h : a.card + s.card < neg.card) :
    ∑ e : Finset X, mask a e * (∏ j ∈ e, d j) * shifted s e.card = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hn : ¬neg ⊆ a := by
      intro hh
      have := Finset.card_le_card hh
      omega
    obtain ⟨i, hi, hia⟩ := Finset.not_subset.mp hn
    simpa only [shifted, Finset.prod_empty, mul_one] using sign_cancel d a i hia (hneg i hi)
  | @insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht] at h
    have hz := ih a (by omega)
    have hz' (i : X) := ih (insert i a) (by have := Finset.card_insert_le i a; omega)
    have term (e : Finset X) :
        mask a e * (∏ j ∈ e, d j) * shifted (insert t s) e.card =
          (∑ i : X, mask (insert i a) e * (∏ j ∈ e, d j) * shifted s e.card)
             - t * (mask a e * (∏ j ∈ e, d j) * shifted s e.card) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← mask_card]
      simp only [shifted, Finset.prod_insert ht]
      ring
    simp_rw [term]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero, Finset.sum_comm]
    simp_rw [hz']
    exact Finset.sum_const_zero

end

/-- Lagrange profile reproducing parity on the selected cardinalities. -/
def profile (u : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ u, ((-1 : ℝ)^i / shifted (u.erase i) i) * shifted (u.erase i) n

theorem profile_hit {u : Finset ℕ} {n : ℕ} (h : n ∈ u) : profile u n = (-1 : ℝ)^n := by
  have hn : shifted (u.erase n) n ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have he := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (by exact_mod_cast he.symm)
  unfold profile
  rw [Finset.sum_eq_single n]
  · exact div_mul_cancel₀ _ hn
  · intro j _ hj
    have he : shifted (u.erase j) n = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, h⟩)
      simp
    rw [he, mul_zero]
  · exact fun hh => (hh h).elim

def val (s : Finset X) (i : X) : ℝ := if i ∈ s then -1 else 1

def chi (s e : Finset X) : ℝ := ∏ i ∈ e, val s i

theorem chi_sign (s e : Finset X) : chi s e = 1 ∨ chi s e = -1 := by
  have h : chi s e * chi s e = 1 := by
    unfold chi
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    unfold val
    split <;> norm_num
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem orthogonal {Q : ℕ} (s t : Finset (Fin Q)) :
    ∑ e : Finset (Fin Q), chi s e * chi t e =
      if s = t then (2 : ℝ)^Q else 0 := by
  by_cases h : s = t
  · subst t
    have hc (e : Finset (Fin Q)) : chi s e * chi s e = 1 := by
      rcases chi_sign s e with h | h <;> simp [h]
    simp [hc, Fintype.card_finset]
  · rw [ite_eq_right h]
    have hn : ¬ ∀ i, i ∈ s ↔ i ∈ t := fun he => h (Finset.ext he)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hv : val s i * val t i = -1 := by
      unfold val
      split <;> split <;> simp_all
    simpa [mask, chi, ← Finset.prod_mul_distrib] using
      sign_cancel (fun i => val s i * val t i) ∅ i (by simp) hv

def factor (Q R n : ℕ) : ℝ := (-1 : ℝ)^n * profile (central Q R) n

def mainPart {Q : ℕ} (R : ℕ) (s t : Finset (Fin Q)) : ℝ :=
  ((2 : ℝ)^Q)⁻¹ * ∑ e : Finset (Fin Q), factor Q R e.card * chi s e * chi t e

theorem main_zero {Q : ℕ} (R : ℕ) (s t : Finset (Fin Q))
    (h : R < (Finset.univ.filter fun j => (j ∈ s ↔ j ∈ t)).card) :
    mainPart R s t = 0 := by
  let d : Fin Q → ℝ := fun i => -(val s i * val t i)
  let neg := Finset.univ.filter fun j => (j ∈ s ↔ j ∈ t)
  have hd (i : Fin Q) (hi : i ∈ neg) : d i = -1 := by
    have hh := (Finset.mem_filter.mp hi).2
    simp only [d, val, hh]
    split <;> norm_num
  let u := central Q R
  have hc (j : ℕ) (hj : j ∈ u) :
      ∑ e : Finset (Fin Q), (∏ i ∈ e, d i) * shifted (u.erase j) e.card = 0 := by
    have he : (∅ : Finset (Fin Q)).card + (u.erase j).card < neg.card := by
      rw [Finset.card_empty, zero_add, Finset.card_erase_of_mem hj]
      simpa [u, central_card, neg] using h
    simpa [mask] using low_cancel d neg hd (u.erase j) ∅ he
  have prod (e : Finset (Fin Q)) :
      ∏ i ∈ e, d i = (-1 : ℝ)^e.card * chi s e * chi t e := by
    simp only [d, Finset.prod_neg, Finset.prod_mul_distrib, chi, mul_assoc]
  have term (e : Finset (Fin Q)) :
      factor Q R e.card * chi s e * chi t e =
        ∑ j ∈ u, ((-1 : ℝ)^j / shifted (u.erase j) j) *
          ((∏ i ∈ e, d i) * shifted (u.erase j) e.card) := by
    rw [prod]
    simp only [factor, profile, u, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold mainPart
  simp_rw [term]
  rw [Finset.sum_comm]
  have hz : ∑ j ∈ u, ∑ e : Finset (Fin Q), ((-1 : ℝ)^j / shifted (u.erase j) j) *
          ((∏ i ∈ e, d i) * shifted (u.erase j) e.card) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Finset.mul_sum, hc j hj, mul_zero]
  rw [hz, mul_zero]

def remainder {Q : ℕ} (R : ℕ) (s e : Finset (Fin Q)) : ℝ :=
  ((2 : ℝ)^Q)⁻¹ * (1-factor Q R e.card) * chi s e

theorem remainder_eq_zero {Q R : ℕ} (s e : Finset (Fin Q))
    (he : e ∉ exceptional Q R) : remainder R s e = 0 := by
  have h : e.card ∈ central Q R := by simpa [exceptional] using he
  simp [remainder, factor, profile_hit h, ← mul_pow]

theorem split_identity {Q : ℕ} (R : ℕ) (s t : Finset (Fin Q)) :
    (if s = t then (1 : ℝ) else 0) =
      mainPart R s t + ∑ e ∈ exceptional Q R, remainder R s e * chi t e := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun e _ he =>
    show remainder R s e * chi t e = 0 by rw [remainder_eq_zero s e he, zero_mul])]
  rw [mainPart, Finset.mul_sum, ← Finset.sum_add_distrib]
  have eq (e : Finset (Fin Q)) :
      ((2 : ℝ)^Q)⁻¹ * (factor Q R e.card * chi s e * chi t e) +
        remainder R s e * chi t e = ((2 : ℝ)^Q)⁻¹ * (chi s e * chi t e) := by
    unfold remainder
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum, orthogonal]
  split <;> simp

end Thirteen.Contraction.Walsh

namespace Thirteen.Contraction
open scoped BigOperators
open Walsh

/-- Decomposes the identity matrix on subsets into a near-complement
    matrix and a sum of a controlled number of signed rank-one terms. -/
theorem kernel (Q R : ℕ) (_hr : 0 < R) :
    ∃ (E : ℕ) (w : Fin E → Finset (Fin Q) → Bool)
      (a : Finset (Fin Q) → Fin E → ℝ) (B : Finset (Fin Q) → Finset (Fin Q) → ℝ),
      E * R^4 ≤ 3 * Q^2 * 2^Q ∧
      (∀ s t, R < (Finset.univ.filter fun j => (j ∈ s ↔ j ∈ t)).card → B s t = 0) ∧
      (∀ s t, (if s=t then (1:ℝ) else 0) =
         B s t + ∑ e, a s e * (if w e t then (1:ℝ) else -1)) := by
  classical
  let u := exceptional Q R
  let ι : Fin u.card ≃ ↥u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  let w := fun (e : Fin u.card) (t : Finset (Fin Q)) => decide (chi t (ι e).val = 1)
  let a := fun (s : Finset (Fin Q)) (e : Fin u.card) => remainder R s (ι e).val
  refine ⟨u.card, w, a, mainPart R, tail Q R, main_zero R, ?_⟩
  intro s t
  have hw (e : Fin u.card) : (if w e t then (1 : ℝ) else -1) = chi t (ι e).val := by
    rcases chi_sign t (ι e).val with h | h <;> norm_num [w, h]
  rw [split_identity R s t]
  congr 1
  simp_rw [hw]
  let f := fun e => remainder R s e * chi t e
  change ∑ e ∈ u, f e = ∑ e, f (ι e).val
  rw [Finset.sum_subtype u (fun e => Iff.rfl) f, ← ι.sum_comp]

end Thirteen.Contraction
