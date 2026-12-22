module

public import Thirteen.Contraction.Scheme

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


open Polynomial

variable {V F T : Type} {I : F → Finset V} {Q m R : ℕ}
  (D : Scheme I T Q m R) (j : Fin Q)

abbrev Arg (I : F → Finset V) (f : F) := ↥(I f) → Bool
abbrev Sel (I : F → Finset V) (m : ℕ) := Occ I → Option (Fin m)

def link (y : Bool) (a : ℝ) : ℝ := if y then a else 1-a
def wire (y : Bool) (a : Poly) : Poly := if y then a else 1-a

theorem eval_wire (y : Bool) (a : Poly) (v : ℝ) :
    (wire y a).eval v = link y (a.eval v) := by
  cases y <;> simp [wire, link]

theorem link_bit (a b : Bool) : link a (bit b) = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [link,bit]

/-- Each wire gets either a base read or a correction from one group. -/
def base (a : ℝ) (y : Bool) (l : Option (Fin m)) :=
  match l with
  | none => link y a
  | some _ => sign y

def shift (o : Occ I) (x : V → Bool) : Poly :=
  D.signal o x - C ((D.signal o x).eval (node j))

def corr (o : Occ I) (x : V → Bool) (l : Option (Fin m)) : Poly :=
  match l with
  | none => 1
  | some g => shift D j o (restrict (D.part j) g x)

theorem shift_linear (o : Occ I) (x : V → Bool) :
    shift D j o x = ∑ g, shift D j o (restrict (D.part j) g x) := by
  unfold shift
  rw [D.linear j o x, eval_finsetSum, map_sum, Finset.sum_sub_distrib]

theorem corr_degree (o : Occ I) (x : V → Bool) (l : Option (Fin m)) :
    (corr D j o x l).natDegree ≤ R := by
  cases l
  · simp [corr]
  · exact (natDegree_sub_le _ _).trans (max_le (D.degree _ _) (by simp))

theorem wire_sum (o : Occ I) (x : V → Bool) (y : Bool) :
    wire y (D.signal o x) =
    ∑ l, C (base ((D.signal o x).eval (node j)) y l) * corr D j o x l := by
  rw [Fintype.sum_option]
  simp only [base, corr, mul_one, ← Finset.mul_sum, ← shift_linear]
  cases y <;> simp [wire,link,sign,shift]


variable [DecidableEq V] [Fintype F] [DecidableEq F]

def coeff (A : F → (V → Bool) → ℝ) (f : F) (y : Arg I f) :=
  A f (fun v => if h : v ∈ I f then y ⟨v,h⟩ else false)

variable (A : F → (V → Bool) → ℝ)

def target (x : V → Bool) : Poly :=
  ∏ f, ∑ y : Arg I f, C (coeff A f y) *
    ∏ v, wire (y v) (D.signal ⟨f,v⟩ x)

def basis (o : Occ I) (x : V → Bool) (y : Bool) (l : Option (Fin m)) :=
  base ((D.signal o x).eval (node j)) y l

def baseTerm (e : Sel I m) (x : V → Bool) (f : F) : ℝ :=
  ∑ y : Arg I f, coeff A f y *
    ∏ v, basis D j ⟨f,v⟩ x (y v) (e ⟨f,v⟩)

def term (e : Sel I m) (x : V → Bool) : Poly :=
  C (∏ f, baseTerm D j A e x f) * ∏ o, corr D j o x (e o)

theorem prod_wired {Z : Type} [CommSemiring Z] (W : ∀ f, Arg I f → Z)
    (a : Occ I → Bool → Z) :
    ∏ f, ∑ y : Arg I f, W f y * ∏ v, a ⟨f,v⟩ (y v) =
      ∑ y : ∀ f, Arg I f, (∏ f, W f (y f)) * ∏ o, a o (y o.1 o.2) := by
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, Fintype.prod_sigma]


theorem target_sum (x : V → Bool) : target D A x = ∑ e, term D j A e x := by
  have hh (e : Sel I m) : (∏ f, baseTerm D j A e x f) =
      ∑ y : ∀ f, Arg I f, (∏ f, coeff A f (y f)) *
        ∏ o, basis D j o x (y o.1 o.2) (e o) :=
    prod_wired _ (fun o y => basis D j o x y (e o))
  simp only [term, hh, map_sum, map_mul, map_prod, Finset.sum_mul]
  rw [Finset.sum_comm, target,
    prod_wired (fun f y => C (coeff A f y)) (fun o y => wire y (D.signal o x))]
  apply Finset.sum_congr rfl
  intro y _
  simp only [wire_sum D j, Fintype.prod_sum, Finset.mul_sum,
    Finset.prod_mul_distrib, mul_assoc, basis]


omit [DecidableEq F] in
theorem target_eval (x : V → Bool)
    (h : ∀ f y, (∀ v ∈ I f, y v = x v) → A f y = A f x) :
    (target D A x).eval 0 = ∏ f, A f x := by
  rw [target, eval_prod]
  apply Finset.prod_congr rfl
  intro f _
  let y₀ : Arg I f := fun v => x v
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_wire, D.start, link_bit]
  rw [Finset.sum_eq_single y₀]
  · simp only [y₀, idV, ↓reduceIte, Finset.prod_const_one, mul_one, coeff]
    apply h f
    intro v hv
    simp [hv]
  · intro y _ hy
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    exact ite_eq_right hv
  · simp

omit [DecidableEq F] in
theorem term_degree (e : Sel I m) (x : V → Bool) :
    (term D j A e x).natDegree ≤ Fintype.card (Occ I) * R := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun o _ => corr_degree D j o x (e o))


variable {O : Type} [Fintype O]

def active (e : O → Option (Fin m)) := (Finset.univ.filter fun o => e o ≠ none).card

def low (O : Type) [Fintype O] [DecidableEq O] (m q : ℕ) : Finset (O → Option (Fin m)) :=
  Finset.univ.filter fun e => active e ≤ q

theorem active_prod {Z : Type} [CommMonoid Z] (e : O → Option (Fin m)) (a : Z) :
    (∏ o, if e o ≠ none then a else 1) = a^(active e) := by
  rw [← Finset.prod_filter]
  simp [active]

theorem term_high (q : ℕ) (e : Sel I m) (x : V → Bool)
    (h : e ∉ low (Occ I) m q) : (X-C (node j))^(q+1) ∣ term D j A e x := by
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
end Thirteen.Contraction
