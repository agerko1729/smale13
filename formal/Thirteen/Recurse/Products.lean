module

public import Thirteen.Recurse.Locality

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

def wiredValue (z : Joint V I w → Bool) :=
  (∏ f, coeff p A f (args z f)) *
    (∏ o, Alphabet.basis p (scheme S L) j o (original z) (aux z o) (e o)) *
    ∏ o, (Alphabet.corr p (scheme S L) j o (original z) (e o)).eval v

omit [DecidableEq F] in
theorem profile_all (z : Joint V I w → Bool) :
    ∑ a, ∏ g, ∏ f, table p S L j A e v a g f z = wiredValue p S L j A e v z := by
  rw [Finset.sum_eq_single (lookup p (scheme S L) j (original z))]
  · simp only [table_expand,gate_expand,↓reduceIte,mul_one,Finset.prod_mul_distrib]
    rw [Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := F)),
      Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Occ I))]
    simp [row_prod,Finset.prod_mul_distrib,wiredValue,mul_assoc]
  · intro a _ ha
    obtain ⟨g,hg⟩ := Function.ne_iff.mp ha.symm
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    rw [table_expand,gate_expand,ite_eq_right hg,mul_zero,zero_mul]
  · simp

theorem expand_term (x : V → Bool) :
    (Alphabet.term p (scheme S L) j A e x).eval v =
      ∑ y : ∀ f, Arg w I f, wiredValue p S L j A e v (joints V I w (x,y)) := by
  simp only [Alphabet.term,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    Alphabet.baseTerm]
  rw [Alphabet.prod_wired _ (fun o y => Alphabet.basis p (scheme S L) j o x y (e o)),
    Finset.sum_mul]
  rfl

variable [Fintype V] [DecidableEq V] (c d : V → ℝ)

def value :=
  weighted (Input p L j g) (Tables F Q m b) (child p S L j A e v a g)
    (liftC c ∘ Subtype.val) (liftD d ∘ Subtype.val)

theorem value_prod (s : ℝ) :
    ∏ g, value p S L j A e v a g c d s =
      ∑ z : Joint V I w → Bool, (∏ g, ∏ f, table p S L j A e v a g f z) *
        mono c d (original z) s := by
  have h := split_weight (paint p L j) (fun g f z => table p S L j A e v a g f z) (liftC c) (liftD d) s
  simp only [table_restrict,lift_mono] at h
  exact h.symm

theorem value_sum (s : ℝ) :
    ∑ a, ∏ g, value p S L j A e v a g c d s =
      ∑ x : V → Bool, (Alphabet.term p (scheme S L) j A e x).eval v * mono c d x s := by
  simp only [value_prod]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,profile_all]
  rw [← (joints V I w).sum_comp,Fintype.sum_prod_type]
  simp only [expand_term,Finset.sum_mul]
  rfl

end Thirteen.Recurse
