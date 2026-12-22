module

public import Thirteen.Contraction.Partition

@[expose] public section

noncomputable section
namespace Thirteen.Assign
open scoped BigOperators
open Contraction

variable {V F U : Type} [Fintype V] [Fintype F] [Fintype U]
  [DecidableEq V] [DecidableEq U] {S : U → Type} [∀ i, Fintype (S i)]
  (p : V → U) (q : F → U) (tag : (V → Bool) → ((i : U) → S i))
  (A : F → (V → Bool) → ℝ)

/-- A local bit assignment and a row of edge labels admit a common extension. -/
def Fits (i : U) (v : S i) (x : V → Bool) : Prop :=
  ∃ y, tag y i = v ∧ ∀ a, p a = i → y a = x a

/-- Each vertex evaluates the checks it owns from its edge labels. -/
def entry (i : U) (v : S i) (x : V → Bool) : ℝ := by
  classical
  exact if h : Fits p tag i v x then
    ∏ f, if q f = i then A f h.choose else 1 else 0

omit [Fintype V] [Fintype U] [DecidableEq V] [∀ i, Fintype (S i)] in
theorem entry_self
    (hread : ∀ f x y, tag x (q f) = tag y (q f) → A f x = A f y)
    (i : U) (x : V → Bool) :
    entry p q tag A i (tag x i) (restrict p i x) =
      ∏ f, if q f = i then A f x else 1 := by
  have h : Fits p tag i (tag x i) (restrict p i x) :=
    ⟨x,rfl,fun a ha => by simp [restrict,ha]⟩
  rw [entry, dite_eq_left h]
  apply Finset.prod_congr rfl
  intro f _
  by_cases hf : q f = i
  · rw [ite_eq_left hf,ite_eq_left hf]
    exact hread _ _ _ (hf ▸ h.choose_spec.1)
  · rw [ite_eq_right hf,ite_eq_right hf]

omit [Fintype V] [DecidableEq V] in
theorem sum_entries
    (hread : ∀ f x y, tag x (q f) = tag y (q f) → A f x = A f y)
    (test : ((i : U) → S i) → ℝ) (hone : ∀ x, test (tag x) = 1)
    (huniq : ∀ x v, test v ≠ 0 →
      (∀ i, Fits p tag i (v i) (restrict p i x)) → v = tag x)
    (x : V → Bool) :
    ∑ v, (∏ i, entry p q tag A i (v i) (restrict p i x)) * test v = ∏ f, A f x := by
  classical
  rw [Finset.sum_eq_single (tag x)]
  · rw [hone,mul_one]
    simp_rw [entry_self p q tag A hread]
    rw [Finset.prod_comm]
    simp
  · intro v _ hv
    by_cases hz : test v = 0
    · rw [hz,mul_zero]
    have hn : ¬ ∀ i, Fits p tag i (v i) (restrict p i x) := fun h => hv (huniq x v hz h)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [entry,dite_eq_right hi]),zero_mul]
  · simp

/-- Each entry sums only the local bit assignments. -/
def table (c b : V → ℝ) (i : U) (v : S i) (s : ℝ) : ℝ :=
  ∑ x : Part p i, entry p q tag A i v (expand p i x) * mono c b (expand p i x) s

theorem assemble
    (hread : ∀ f x y, tag x (q f) = tag y (q f) → A f x = A f y)
    (test : ((i : U) → S i) → ℝ) (hone : ∀ x, test (tag x) = 1)
    (huniq : ∀ x v, test v ≠ 0 →
      (∀ i, Fits p tag i (v i) (restrict p i x)) → v = tag x)
    (c b : V → ℝ) (s : ℝ) :
    ∑ v, (∏ i, table p q tag A c b i (v i) s) * test v = weighted V F A c b s := by
  have key (v : (i : U) → S i) :
      ∏ i, table p q tag A c b i (v i) s =
        ∑ x, (∏ i, entry p q tag A i (v i) (restrict p i x)) * mono c b x s := by
    unfold table
    rw [← separate_sum p (fun i x => entry p q tag A i (v i) x * mono c b x s)]
    simp only [Finset.prod_mul_distrib, ← mono_sep]
  simp_rw [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold weighted
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_right_comm _ (mono c b x s), ← Finset.sum_mul]
  rw [sum_entries p q tag A hread test hone huniq]
  rfl

end Thirteen.Assign
