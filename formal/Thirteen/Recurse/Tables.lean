module

public import Thirteen.Recurse.Divide

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open Set Filter Topology
open scoped NNReal

open scoped BigOperators
open Contraction Alphabet
variable {V B F : Type} {I : F → Finset B} {Q m b w R E : ℕ}
  (p : Pack V B w) (S : Split Q R E) (L : Layout I Q m b)
  (j : Fin Q) (A : F → (V → Bool) → ℝ) (e : Sel I (m*2^w)) (v : ℝ)
  (a : Fin m → Label w → Tag Q m b E) (g : Fin m)

def args (z : Joint V I w → Bool) (f : F) : Arg w I f := fun u => aux z ⟨f,u⟩

def gate (k : Box Q m b) (z : Joint V I w → Bool) : ℝ :=
  if ∀ l, tag S L (feature p (part L j) g (original z) l) k = a g l k then 1 else 0

def row (o : Occ I) (z : Joint V I w → Bool) : ℝ :=
  (if owner L j o.1 = g then
    base (query S L j o (fun h => a h (aux z o))
      (feature p (part L j) g (original z) (aux z o))) (aux z o) (e o) else 1) *
  localCorr (scheme S L) j e v o g (feature p (part L j) g (original z))

variable [DecidableEq B] [Fintype F]

def table (f : Tables F Q m b) (z : Joint V I w → Bool) : ℝ :=
  match f with
  | Sum.inl f => if owner L j f = g then coeff p A f (args z f) else 1
  | Sum.inr k => gate p S L j a g k z *
      ∏ o, if (L.place o).1 = k then row p S L j e v a g o z else 1

def child (f : Tables F Q m b) (z : Input p L j g → Bool) : ℝ :=
  table p S L j A e v a g f (expand (paint p L j) g z)

theorem table_expand (z : Joint V I w → Bool) :
    ∏ f, table p S L j A e v a g f z =
    (∏ f, if owner L j f = g then coeff p A f (args z f) else 1) *
      (∏ k, gate p S L j a g k z) * ∏ o, row p S L j e v a g o z := by
  rw [Fintype.prod_sum_type]
  simp only [table,Finset.prod_mul_distrib,← mul_assoc]
  rw [Finset.prod_comm (s := Finset.univ (α := Box Q m b)) (t := Finset.univ (α := Occ I))]
  simp

omit [DecidableEq B] [Fintype F] in
theorem gate_expand (z : Joint V I w → Bool) :
    ∏ k, gate p S L j a g k z =
      if lookup p (scheme S L) j (original z) g = a g then 1 else 0 := by
  by_cases h : lookup p (scheme S L) j (original z) g = a g
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro k _
    exact ite_eq_left (fun l => congrFun (congrFun h l) k)
  · rw [ite_eq_right h]
    obtain ⟨l,hl⟩ := Function.ne_iff.mp h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hl
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right (fun he => hk (he l)))

omit [DecidableEq B] [Fintype F] in
theorem row_prod (o : Occ I) (z : Joint V I w → Bool) :
    ∏ g, row p S L j e v (lookup p (scheme S L) j (original z)) g o z =
      basis p (scheme S L) j o (original z) (aux z o) (e o) *
        (corr p (scheme S L) j o (original z) (e o)).eval v := by
  rw [Alphabet.corr_eval]
  simp only [row,Finset.prod_mul_distrib]
  congr 1
  simp only [Alphabet.basis,Alphabet.wire,(scheme S L).local_read]
  simp
  rfl

end Thirteen.Recurse
