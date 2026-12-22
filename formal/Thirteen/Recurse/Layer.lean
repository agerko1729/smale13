module

public import Thirteen.Recurse.Products

@[expose] public section

noncomputable section
namespace Thirteen.Recurse

open scoped BigOperators
open Contraction Alphabet
variable {V B F : Type} {I : F → Finset B} {Q m b w R E : ℕ}
  (p : Pack V B w) (S : Split Q R E) (L : Layout I Q m b)
  (j : Fin Q) (A : F → (V → Bool) → ℝ) (e : Sel I (m*2^w)) (v : ℝ)
  (a : Fin m → Label w → Tag Q m b E) (g : Fin m)

variable [DecidableEq B] [Fintype F] [DecidableEq F]

abbrev Index (I : F → Finset B) (w Q m b E M q : ℕ) :=
  Fin Q × ↥(low (Occ I) (m*2^w) q) × Fin (M+1) × (Fin m → Label w → Tag Q m b E)

theorem index_card (I : F → Finset B) (w Q m b E M q : ℕ) :
    Fintype.card (Index I w Q m b E M q) = Alphabet.count I (Tag Q m b E) w Q m M q := by
  simp [Index,Alphabet.count,mul_assoc]

variable [Fintype V] [DecidableEq V] {M q : ℕ} (c d : V → ℝ)

def subtree (u : Index I w Q m b E M q) (g : Fin m) :=
  value p S L u.1 A u.2.1 u.2.2.1.val u.2.2.2 g c d

/-- A round of Hermite recovery leaves independent weighted diagrams. -/
theorem layer (hM : Fintype.card (Occ I) * R ≤ M) (hQ : M < Q*(q+1))
    (ha : ∀ f x y, (∀ v, p.block v ∈ I f → x v = y v) → A f x = A f y) :
    ∃ k : Index I w Q m b E M q → ℝ,
      weighted V F A c d = fun s => ∑ u, k u * ∏ g, subtree p S L A c d u g s := by
  let D := scheme S L
  obtain ⟨k,hk⟩ := recover (low (Occ I) (m*2^w) q) (Alphabet.target p D A)
    (fun j => Alphabet.term p D j A) hQ
    (fun j x => Alphabet.target_sum p D j A x)
    (fun j e x => (Alphabet.term_degree p D j A e x).trans hM)
    (fun j e x he => Alphabet.term_high p D j A q e x he)
  refine ⟨fun u => k u.1 u.2.1 u.2.2.1,?_⟩
  funext s
  have hr (x : V → Bool) : (∏ f, A f x) =
      ∑ j, ∑ e, ∑ i, k j e i * (Alphabet.term p D j A e x).eval (i.val : ℝ) := by
    rw [← Alphabet.target_eval p D A x (fun f y => ha f y x),hk]
  change ∑ x, (∏ f, A f x) * mono c d x s = _
  simp only [hr,Finset.sum_mul,Index,Fintype.sum_prod_type,subtree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,value_sum,Finset.mul_sum]
  simp only [mul_assoc,D]

end Thirteen.Recurse
