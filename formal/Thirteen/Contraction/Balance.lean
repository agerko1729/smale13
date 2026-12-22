module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators

section

variable {ι α β : Type} [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]

/-- The discrepancy vector for assignment to color b. -/
def bonus (b y : β) : ℝ := (if b = y then (Fintype.card β : ℝ) else 0) - 1

private theorem bonus_sum (y : β) : ∑ b, bonus b y = 0 := by
  simp [bonus, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private theorem bonus_sq [Nonempty β] (b y : β) :
    (bonus b y)^2 ≤ (Fintype.card β : ℝ)^2 := by
  have h : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
  unfold bonus
  split <;> nlinarith

/-- Scaled load minus the total load. -/
def load (s : Finset ι) (w : ι → α → ℝ) (f : ι → β) (a : α) (b : β) : ℝ :=
  ∑ x ∈ s, w x a * bonus (f x) b

omit [Fintype α] in
private theorem load_insert (s : Finset ι) (w : ι → α → ℝ) (f : ι → β)
    {x : ι} (hx : x ∉ s) (y : β) (a : α) (b : β) :
    load (insert x s) w (Function.update f x y) a b =
      w x a * bonus y b + load s w f a b := by
  unfold load
  rw [Finset.sum_insert hx, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≠ x := fun h => hx (h ▸ hj)
  rw [Function.update_of_ne h]


/-- A next color with nonpositive first variation of the squared discrepancies. -/
private theorem descent [Nonempty β] (w : α → ℝ) (a : α → β → ℝ) :
    ∃ y : β, ∑ i, ∑ j, (a i j * w i) * bonus y j ≤ 0 := by
  have hz : ∑ y : β, ∑ i, ∑ j, (a i j * w i) * bonus y j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, bonus_sum, mul_zero]
    simp
  by_contra! hn
  have hp := Finset.sum_pos (fun y _ => hn y) (Finset.univ_nonempty (α := β))
  rw [hz] at hp
  exact lt_irrefl _ hp

/-- Every finite list of vectors admits a coloring with small squared discrepancy. -/
theorem color_discrepancy [Nonempty β] (s : Finset ι) (w : ι → α → ℝ) :
    ∃ f : ι → β, ∑ a, ∑ b, (load s w f a b)^2 ≤
      (Fintype.card β : ℝ)^3 * ∑ x ∈ s, ∑ a, (w x a)^2 := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => Classical.choice (inferInstance : Nonempty β), by simp [load]⟩
  | @insert x s hx ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨y, hy⟩ := descent (w x) (load s w f)
    refine ⟨Function.update f x y, ?_⟩
    simp only [load_insert s w f hx, Finset.sum_insert hx, mul_add]
    calc
      _ ≤ ∑ a, ∑ b, ((Fintype.card β : ℝ)^2 * (w x a)^2 +
           2 * (load s w f a b * w x a * bonus y b) + (load s w f a b)^2) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        nlinarith only [mul_nonneg (sq_nonneg (w x a)) (sub_nonneg.mpr (bonus_sq y b))]
      _ = (Fintype.card β : ℝ)^3 * (∑ a, (w x a)^2) +
          2 * (∑ a, ∑ b, load s w f a b * w x a * bonus y b) +
          (∑ a, ∑ b, (load s w f a b)^2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := by linarith only [hy, hf]


omit [Fintype α] [DecidableEq ι] in
private theorem load_nat (s : Finset ι) (w : ι → α → ℕ) (f : ι → β) (a : α) (b : β) :
    load s (fun x i => (w x i : ℝ)) f a b =
    (∑ x ∈ s.filter (fun x => f x = b), w x a : ℕ) * (Fintype.card β : ℝ) -
      (∑ x ∈ s, w x a : ℕ) := by
  simp only [load, bonus, mul_sub, mul_one, Finset.sum_sub_distrib, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_filter, mul_ite, mul_zero, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]

/-- Balancing arbitrary coordinate loads when each entry is small. -/
theorem balance [Nonempty β] [Fintype ι]
    (w : ι → α → ℕ) (N C T : ℕ)
    (hl : ∀ x i, w x i * ((C+1) * (Fintype.card β)^3 * T^2) ≤ N)
    (ht : ∑ x, ∑ i, w x i ≤ C*N) :
    ∃ f : ι → β, ∀ a b,
      (∑ x ∈ Finset.univ.filter (fun x => f x = b), w x a) * Fintype.card β * T
      ≤ (∑ x, w x a) * T + N := by
  obtain ⟨f, hf⟩ := color_discrepancy (β := β) Finset.univ (fun x i => (w x i : ℝ))
  refine ⟨f, fun a b => ?_⟩
  let l := load Finset.univ (fun x i => (w x i : ℝ)) f
  let B : ℝ := Fintype.card β
  have e : (l a b)^2 ≤ B^3 * ∑ x, ∑ i, (w x i : ℝ)^2 := by
    apply le_trans _ hf
    calc
      _ ≤ ∑ j, (l a j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (l a j)) (Finset.mem_univ b)
      _ ≤ ∑ i, ∑ j, (l i j)^2 :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (l i j)))
          (Finset.mem_univ a)
  have hh : ((C:ℝ)+1) * B^3 * T^2 * (∑ x, ∑ i, (w x i : ℝ)^2) ≤
      (N:ℝ) * (∑ x, ∑ i, (w x i : ℝ)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro i _
    have hhx : (w x i : ℝ) * ((C+1) * B^3 * T^2) ≤ N := by
      dsimp only [B]
      exact_mod_cast hl x i
    nlinarith only [mul_le_mul_of_nonneg_right hhx (Nat.cast_nonneg (α := ℝ) (w x i))]
  have hs : (∑ x, ∑ i, (w x i : ℝ)) ≤ (C:ℝ)*N := by exact_mod_cast ht
  have hmul : ((C:ℝ)+1) * (l a b * T)^2 ≤ ((C:ℝ)+1) * (N:ℝ)^2 := by
    have he := mul_le_mul_of_nonneg_left e (show 0 ≤ ((C:ℝ)+1)*T^2 by positivity)
    have ha := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)
    nlinarith only [he, hh, ha, sq_nonneg (N:ℝ)]
  have hq := le_of_mul_le_mul_left hmul (show 0 < (C:ℝ)+1 by positivity)
  have hlb : l a b * T ≤ N := by nlinarith only [hq, Nat.cast_nonneg (α := ℝ) N]
  dsimp only [l] at hlb
  rw [load_nat, sub_mul, sub_le_iff_le_add'] at hlb
  exact_mod_cast hlb

end
end Thirteen.Contraction
