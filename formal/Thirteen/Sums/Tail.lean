module

public import Thirteen.Contraction.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

open Thirteen.Contraction.Walsh
variable {X : Type} [DecidableEq X]

private theorem laplace (a : ℝ) (s : Finset X) :
    ∑ t ∈ s.powerset, Real.exp (a*delta s t) = (2*Real.cosh a)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, Finset.card_insert_of_notMem hi,
      pow_succ,← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.notMem_mono (Finset.mem_powerset.mp ht) hi
    have h₁ : a * delta (insert i s) t = a * delta s t + -a := by
      simp only [delta, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      ring
    have h₂ : a * delta (insert i s) (insert i t) = a * delta s t + a := by
      simp only [delta, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem ht',
        Nat.cast_add, Nat.cast_one]
      ring
    rw [h₁,h₂,Real.exp_add,Real.exp_add,Real.cosh_eq]
    ring

theorem chernoff (Q R : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (exceptional Q R).card * Real.exp (a*R) ≤
      2*(2 : ℝ)^Q * Real.exp ((Q : ℝ)*(a^2/2)) := by
  let s : Finset (Fin Q) := Finset.univ
  have hc : s.card = Q := by simp [s]
  let m := fun e => Real.exp (a*delta s e) + Real.exp ((-a)*delta s e)
  have point (e : Finset (Fin Q)) (he : e ∈ exceptional Q R) :
      Real.exp (a*R) ≤ m e := by
    have hv := (Finset.mem_filter.mp he).2
    simp only [central, Finset.mem_Icc] at hv
    have he' : 2 * e.card + R ≤ Q ∨ Q + R ≤ 2 * e.card := by omega
    rcases he' with hh | hh
    · have h : 2 * (e.card : ℝ) + R ≤ Q := by exact_mod_cast hh
      have hl : (R : ℝ) ≤ -delta s e := by unfold delta; rw [hc]; linarith
      have hd := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl ha)
      rw [mul_neg,← neg_mul] at hd
      exact hd.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · have h : (Q : ℝ) + R ≤ 2 * (e.card : ℝ) := by exact_mod_cast hh
      have hl : (R : ℝ) ≤ delta s e := by unfold delta; rw [hc]; linarith
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl ha)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  calc
    _ = ∑ _ ∈ exceptional Q R, Real.exp (a*R) := by simp
    _ ≤ ∑ e ∈ exceptional Q R, m e := Finset.sum_le_sum point
    _ ≤ ∑ e ∈ s.powerset, m e := Finset.sum_le_sum_of_subset_of_nonneg
      (by simp [s]) (by intros; unfold m; positivity)
    _ = 2*(2 : ℝ)^Q * (Real.cosh a)^Q := by
      unfold m
      rw [Finset.sum_add_distrib,laplace,laplace,Real.cosh_neg,hc,mul_pow]
      ring
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) _) (by positivity)


theorem sharp_tail (i D : ℕ) (hD : 0 < D) :
    (exceptional (D*(2*i*D)) (2*i*D)).card * 2^i ≤ 2*2^(D*(2*i*D)) := by
  let R := 2*i*D
  let Q := D*R
  let a := (D : ℝ)⁻¹
  have hx : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have he : a * R = (i:ℝ) + i := by
    unfold R a
    push_cast
    field_simp
    ring
  have he' : (Q:ℝ)*(a^2/2) = i := by
    unfold Q R a
    push_cast
    field_simp
  have hu := chernoff Q R a (by unfold a; positivity)
  rw [he,he',Real.exp_add,← mul_assoc] at hu
  have hv : (exceptional Q R).card * Real.exp (i : ℝ) ≤ 2*(2:ℝ)^Q :=
    le_of_mul_le_mul_right hu (Real.exp_pos _)
  have hb : (2:ℝ)^i ≤ Real.exp (i:ℝ) := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h i
  change (exceptional Q R).card * 2^i ≤ 2*2^Q
  exact_mod_cast (mul_le_mul_of_nonneg_left hb (by positivity)).trans hv

theorem kernel_size (Q R : ℕ) :
    ∃ (E : ℕ) (w : Fin E → Finset (Fin Q) → Bool)
      (a : Finset (Fin Q) → Fin E → ℝ) (B : Finset (Fin Q) → Finset (Fin Q) → ℝ),
      E = (exceptional Q R).card ∧
      (∀ s t, R < (Finset.univ.filter fun j => (j ∈ s ↔ j ∈ t)).card → B s t = 0) ∧
      (∀ s t, (if s=t then (1:ℝ) else 0) =
         B s t + ∑ e, a s e * (if w e t then (1:ℝ) else -1)) := by
  classical
  let u := exceptional Q R
  let ι : Fin u.card ≃ ↥u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  let w := fun (e : Fin u.card) (t : Finset (Fin Q)) => decide (chi t (ι e).val = 1)
  let a := fun (s : Finset (Fin Q)) (e : Fin u.card) => remainder R s (ι e).val
  refine ⟨u.card, w, a, mainPart R, rfl, main_zero R, ?_⟩
  intro s t
  have hw (e : Fin u.card) : (if w e t then (1 : ℝ) else -1) = chi t (ι e).val := by
    rcases chi_sign t (ι e).val with h | h <;> norm_num [w, h]
  rw [split_identity R s t]
  congr 1
  simp_rw [hw]
  let f := fun e => remainder R s e * chi t e
  change ∑ e ∈ u, f e = ∑ e, f (ι e).val
  rw [Finset.sum_subtype u (fun e => Iff.rfl) f, ← ι.sum_comp]


end Thirteen.Sums
