module

public import Thirteen.Contraction.Partition
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


open Polynomial
variable {V F T : Type} {Q m R : ℕ}

abbrev Poly := Polynomial ℝ
abbrev node (j : Fin Q) : ℝ := j.val + 1
def bit (b : Bool) : ℝ := if b then 1 else 0
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Signals interpolate the given assignment at zero. At positive nodes they
can be read locally from one group and a tuple of shared profiles. -/
structure Scheme (I : F → Finset V) (T : Type) (Q m R : ℕ) where
  part : Fin Q → V → Fin m
  owner : Fin Q → F → Fin m
  tag : (V → Bool) → T
  signal : Occ I → (V → Bool) → Poly
  read : Fin Q → Occ I → (Fin m → T) → (V → Bool) → ℝ
  degree : ∀ o x, (signal o x).natDegree ≤ R
  start : ∀ o x, (signal o x).eval 0 = bit (x (idV I o))
  linear : ∀ j o x, signal o x = ∑ g, signal o (restrict (part j) g x)
  local_read : ∀ j o x, (signal o x).eval (node j) =
    read j o (fun g => tag (restrict (part j) g x)) (restrict (part j) (owner j o.1) x)


def agree (s t : Mask Q) := Finset.univ.filter fun j => (j ∈ s ↔ j ∈ t)

variable {E : ℕ}
/-- Identity splits into a sparse matrix and a signed low rank matrix. -/
structure Split (Q R E : ℕ) where
  w : Fin E → Mask Q → Bool
  a : Mask Q → Fin E → ℝ
  B : Mask Q → Mask Q → ℝ
  sparse : ∀ s t, R < (agree s t).card → B s t = 0
  identity : ∀ s t, (if s=t then 1 else 0) = B s t + ∑ e, a s e * sign (w e t)

def eraseAt (j : Fin Q) : Poly := 1 - C ((node j)⁻¹) * X

variable (B : Split Q R E)
def move (s t : Mask Q) : Poly := C (B.B s t) * ∏ j ∈ agree s t, eraseAt j

def fixed (s t : Mask Q) := ∑ e, B.a s e * sign (B.w e t)


theorem eraseAt_degree (j : Fin Q) : (eraseAt j).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans_eq natDegree_X

theorem move_degree (s t : Mask Q) : (move B s t).natDegree ≤ R := by
  by_cases h : R < (agree s t).card
  · simp [move, B.sparse s t h]
  calc
    _ ≤ (∏ j ∈ agree s t, eraseAt j).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ j ∈ agree s t, (eraseAt j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ agree s t, 1 := Finset.sum_le_sum (fun j _ => eraseAt_degree j)
    _ ≤ R := by simpa using (le_of_not_gt h)

theorem move_start (s t : Mask Q) : (move B s t).eval 0 = B.B s t := by
  simp [move, eval_prod, eraseAt]

theorem move_local (s t : Mask Q) (j : Fin Q) (h : j ∈ s ↔ j ∈ t) :
    (move B s t).eval (node j) = 0 := by
  have hn : node j ≠ 0 := ne_of_gt (by unfold node; positivity)
  rw [move, eval_mul, eval_prod, Finset.prod_eq_zero (show j ∈ agree s t by simp [agree, h]),
    mul_zero]
  simp [eraseAt, hn]


variable {b : ℕ} {I : F → Finset V} (L : Layout I Q m b)

/-- A slot not used by the embedding is filled with zero. -/
def fill (x : V → Bool) (r : Slot Q m b) : Bool :=
  Function.extend L.place (fun o => x (idV I o)) (fun _ => false) r

theorem fill_place (x : V → Bool) (o : Occ I) :
    fill L x (L.place o) = x (idV I o) := L.place.injective.extend_apply _ _ _

def part (j : Fin Q) (v : V) := L.variableName v j
def owner (j : Fin Q) (f : F) := L.tableName f j

theorem fill_restrict (j : Fin Q) (g : Fin m) (x : V → Bool) (r : Slot Q m b) :
    fill L (restrict (part L j) g x) r =
      if (actual r).1 j = g then fill L x r else false := by
  by_cases h : ∃ o, L.place o = r
  · obtain ⟨o,rfl⟩ := h
    rw [fill_place, fill_place, L.labels]
    rfl
  simp [fill, Function.extend_apply', h]

theorem fill_linear (j : Fin Q) (x : V → Bool) (r : Slot Q m b) :
    bit (fill L x r) = ∑ g, bit (fill L (restrict (part L j) g x) r) := by
  simp only [fill_restrict, apply_ite bit, show bit false = 0 from rfl]
  simp

theorem fill_local (j : Fin Q) (o : Occ I) (t : Mask Q) (x : V → Bool)
    (h : ¬ (j ∈ (L.place o).2 ↔ j ∈ t)) :
    fill L (restrict (part L j) (owner L j o.1) x) ((L.place o).1,t) =
      fill L x ((L.place o).1,t) := by
  rw [fill_restrict, ite_eq_left]
  have := orient_cross (L.place o).1.2 (L.place o).2 t j h
  have hl := congrArg (fun y : Labels Q m => y.2 j) (L.labels o)
  exact this.symm.trans hl


/-- A profile counts positive and negative bits separately in each signed sum. -/
abbrev Tag (Q m b E : ℕ) := Box Q m b → Fin E → Bool → Fin (2^Q+1)
def tag (x : V → Bool) : Tag Q m b E := fun r e k =>
  ⟨(Finset.univ.filter fun t => B.w e t = k ∧ fill L x (r,t) = true).card, by
    apply Nat.lt_succ_of_le
    simpa using (Finset.card_filter_le Finset.univ
      (fun t => B.w e t = k ∧ fill L x (r,t) = true))⟩

def countDiff (w : Tag Q m b E) (r : Box Q m b) (e : Fin E) : ℝ :=
  (w r e true).val - (w r e false).val

theorem countDiff_tag (x : V → Bool) (r : Box Q m b) (e : Fin E) :
    countDiff (tag B L x) r e = ∑ t, sign (B.w e t) * bit (fill L x (r,t)) := by
  simp only [countDiff, tag, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases B.w e t <;> cases fill L x (r,t) <;> simp [sign, bit]

def signal (o : Occ I) (x : V → Bool) : Poly :=
  ∑ t, C (bit (fill L x ((L.place o).1,t))) * (move B (L.place o).2 t + C (fixed B (L.place o).2 t))

theorem signal_degree (o : Occ I) (x : V → Bool) : (signal B L o x).natDegree ≤ R := by
  apply natDegree_sum_le_of_forall_le
  intro t _
  refine (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_add_le_of_degree_le (move_degree _ _ _) (by simp)

theorem signal_start (o : Occ I) (x : V → Bool) :
    (signal B L o x).eval 0 = bit (x (idV I o)) := by
  simp only [signal, eval_finsetSum, eval_mul, eval_add, eval_C, move_start, fixed, ← B.identity]
  simp [fill_place]

theorem signal_linear (j : Fin Q) (o : Occ I) (x : V → Bool) :
    signal B L o x = ∑ g, signal B L o (restrict (part L j) g x) := by
  unfold signal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [fill_linear L j x, map_sum, Finset.sum_mul]


def measure (r : Box Q m b) (s : Mask Q) (x : V → Bool) :=
  ∑ t, bit (fill L x (r,t)) * fixed B s t

theorem measure_tag (r : Box Q m b) (s : Mask Q) (x : V → Bool) :
    measure B L r s x = ∑ e, B.a s e * countDiff (tag B L x) r e := by
  simp only [measure, fixed, countDiff_tag, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem measure_linear (j : Fin Q) (r : Box Q m b) (s : Mask Q) (x : V → Bool) :
    measure B L r s x = ∑ g, measure B L r s (restrict (part L j) g x) := by
  unfold measure
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [fill_linear L j x, Finset.sum_mul]

def query (j : Fin Q) (o : Occ I) (w : Fin m → Tag Q m b E) (x : V → Bool) : ℝ :=
  (∑ t, bit (fill L x ((L.place o).1,t)) * (move B (L.place o).2 t).eval (node j)) +
  ∑ g, ∑ e, B.a (L.place o).2 e * countDiff (w g) (L.place o).1 e

theorem signal_read (j : Fin Q) (o : Occ I) (x : V → Bool) :
    (signal B L o x).eval (node j) =
    query B L j o (fun g => tag B L (restrict (part L j) g x))
      (restrict (part L j) (owner L j o.1) x) := by
  simp only [signal, eval_finsetSum, eval_mul, eval_add, eval_C, mul_add, Finset.sum_add_distrib,
    query, ← measure_tag, ← measure_linear]
  apply congrArg₂ (· + ·) _ rfl
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : j ∈ (L.place o).2 ↔ j ∈ t
  · rw [move_local B _ _ _ h, mul_zero, mul_zero]
  · rw [fill_local L j o t x h]

def scheme : Scheme I (Tag Q m b E) Q m R where
  part := part L
  owner := owner L
  tag := tag B L
  signal := signal B L
  read := query B L
  degree := signal_degree B L
  start := signal_start B L
  linear := signal_linear B L
  local_read := signal_read B L

end
end Thirteen.Contraction
