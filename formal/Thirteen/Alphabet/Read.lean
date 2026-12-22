module

public import Thirteen.Alphabet.Pack
public import Thirteen.Contraction.Expansion

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section


open Polynomial
open Contraction (Scheme Poly Occ node shift shift_linear bit idV Sel low active active_prod)

variable {V B F T : Type} {I : F → Finset B} {Q m R w : ℕ}
  (p : Pack V B w) (D : Scheme I T Q m R) (j : Fin Q)

abbrev Arg (w : ℕ) (I : F → Finset B) (f : F) := ↥(I f) → Label w

def dest (m w : ℕ) : Fin (m*2^w) ≃ Fin m × Label w :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def wire (o : Occ I) (x : V → Bool) (y : Label w) : Poly := D.signal o (hot p x y)

def base (a : ℝ) (y : Label w) (l : Option (Fin (m*2^w))) : ℝ :=
  match l with
  | none => a
  | some k => if y = (dest m w k).2 then 1 else 0

def corr (o : Occ I) (x : V → Bool) (l : Option (Fin (m*2^w))) : Poly :=
  match l with
  | none => 1
  | some k => shift D j o (feature p (D.part j) (dest m w k).1 x (dest m w k).2)

theorem corr_degree (o : Occ I) (x : V → Bool) (l : Option (Fin (m*2^w))) :
    (corr p D j o x l).natDegree ≤ R := by
  cases l
  · simp [corr]
  · exact (natDegree_sub_le _ _).trans (max_le (D.degree _ _) (by simp))

theorem wire_sum (o : Occ I) (x : V → Bool) (y : Label w) :
    wire p D o x y =
    ∑ l, C (base ((wire p D o x y).eval (node j)) y l) * corr p D j o x l := by
  rw [Fintype.sum_option, ← (dest m w).symm.sum_comp, Fintype.sum_prod_type]
  simp [base, corr, apply_ite, feature, ← shift_linear]
  simp [wire, shift]

theorem wire_start (o : Occ I) (x : V → Bool) (y : Label w) :
    (wire p D o x y).eval 0 = if y = assign p x (idV I o) then 1 else 0 := by
  simp [wire, D.start, hot, bit, eq_comm]


variable [DecidableEq B] [Fintype F] [DecidableEq F]

def coeff (A : F → (V → Bool) → ℝ) (f : F) (y : Arg w I f) :=
  A f (fun v => if h : p.block v ∈ I f then y ⟨_,h⟩ (p.index v) else false)

variable (A : F → (V → Bool) → ℝ)

def target (x : V → Bool) : Poly :=
  ∏ f, ∑ y : Arg w I f, C (coeff p A f y) *
    ∏ v, wire p D ⟨f,v⟩ x (y v)

def basis (o : Occ I) (x : V → Bool) (y : Label w) (l : Option (Fin (m*2^w))) :=
  base ((wire p D o x y).eval (node j)) y l

def baseTerm (e : Sel I (m*2^w)) (x : V → Bool) (f : F) : ℝ :=
  ∑ y : Arg w I f, coeff p A f y *
    ∏ v, basis p D j ⟨f,v⟩ x (y v) (e ⟨f,v⟩)

def term (e : Sel I (m*2^w)) (x : V → Bool) : Poly :=
  C (∏ f, baseTerm p D j A e x f) * ∏ o, corr p D j o x (e o)

theorem prod_wired {Z : Type} [CommSemiring Z] (W : ∀ f, Arg w I f → Z)
    (a : Occ I → Label w → Z) :
    ∏ f, ∑ y : Arg w I f, W f y * ∏ v, a ⟨f,v⟩ (y v) =
      ∑ y : ∀ f, Arg w I f, (∏ f, W f (y f)) * ∏ o, a o (y o.1 o.2) := by
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, Fintype.prod_sigma]


theorem target_sum (x : V → Bool) : target p D A x = ∑ e, term p D j A e x := by
  have hh (e : Sel I (m*2^w)) : (∏ f, baseTerm p D j A e x f) =
      ∑ y : ∀ f, Arg w I f, (∏ f, coeff p A f (y f)) *
        ∏ o, basis p D j o x (y o.1 o.2) (e o) :=
    prod_wired _ (fun o y => basis p D j o x y (e o))
  simp only [term, hh, map_sum, map_mul, map_prod, Finset.sum_mul]
  rw [Finset.sum_comm, target,
    prod_wired (fun f y => C (coeff p A f y)) (fun o y => wire p D o x y)]
  apply Finset.sum_congr rfl
  intro y _
  conv_lhs =>
    enter [2,2,o]
    rw [wire_sum p D j]
  simp only [Fintype.prod_sum, Finset.mul_sum,
    Finset.prod_mul_distrib, mul_assoc, basis]


omit [DecidableEq F] in
theorem target_eval (x : V → Bool)
    (h : ∀ f y, (∀ v, p.block v ∈ I f → y v = x v) → A f y = A f x) :
    (target p D A x).eval 0 = ∏ f, A f x := by
  rw [target, eval_prod]
  apply Finset.prod_congr rfl
  intro f _
  let y₀ : Arg w I f := fun b => assign p x b
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, wire_start]
  rw [Finset.sum_eq_single y₀]
  · simp only [y₀, idV, ↓reduceIte, Finset.prod_const_one, mul_one, coeff]
    apply h f
    intro v hv
    simp [hv, assign_apply]
  · intro y _ hy
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    exact ite_eq_right hv
  · simp

omit [DecidableEq F] in
theorem term_degree (e : Sel I (m*2^w)) (x : V → Bool) :
    (term p D j A e x).natDegree ≤ Fintype.card (Occ I) * R := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun o _ => corr_degree p D j o x (e o))


theorem term_high (q : ℕ) (e : Sel I (m*2^w)) (x : V → Bool)
    (h : e ∉ low (Occ I) (m*2^w) q) : (X-C (node j))^(q+1) ∣ term p D j A e x := by
  have hh : q+1 ≤ active e := by simpa [low] using h
  apply dvd_trans (pow_dvd_pow _ hh)
  unfold term
  apply dvd_mul_of_dvd_right _ _
  rw [← active_prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro o _
  cases e o
  · simp
  · rw [ite_eq_left (by simp), dvd_iff_isRoot]
    simp [corr, shift, IsRoot]


end
end Thirteen.Alphabet
