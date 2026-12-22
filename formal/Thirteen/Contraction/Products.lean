module

public import Thirteen.Contraction.Expansion
public import Thirteen.Contraction.Recovery

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


open Polynomial

variable {V F T : Type} {I : F → Finset V} {Q m R : ℕ}
  (D : Scheme I T Q m R) (j : Fin Q)

def lookup (x : V → Bool) (g : Fin m) := D.tag (restrict (D.part j) g x)

variable [DecidableEq V] (A : F → (V → Bool) → ℝ) (e : Sel I m)

def localBase (w : Fin m → T) (z : V → Bool) (f : F) :=
  ∑ y : Arg I f, coeff A f y * ∏ v, base (D.read j ⟨f,v⟩ w z) (y v) (e ⟨f,v⟩)

theorem base_read (x : V → Bool) (f : F) :
    baseTerm D j A e x f =
      localBase D j A e (lookup D j x) (restrict (D.part j) (D.owner j f) x) f := by
  simp only [baseTerm, basis, D.local_read, localBase]
  rfl

omit [DecidableEq V] in
theorem corr_eval (x : V → Bool) (o : Occ I) (v : ℝ) :
    (corr D j o x (e o)).eval v =
    ∏ g, if e o = some g then (shift D j o (restrict (D.part j) g x)).eval v else 1 := by
  cases e o <;> simp [corr]

variable [Fintype F]

def localEval (g₀ : Fin m) (v c : ℝ) (w : Fin m → T) (g : Fin m) (z : V → Bool) :=
  (if g = g₀ then c else 1) *
  (∏ f, if D.owner j f = g then localBase D j A e w z f else 1) *
  ∏ o, if e o = some g then (shift D j o z).eval v else 1

theorem term_eval (g₀ : Fin m) (v c : ℝ) (x : V → Bool) :
    c * (term D j A e x).eval v =
    ∏ g, localEval D j A e g₀ v c (lookup D j x) g (restrict (D.part j) g x) := by
  simp only [term, eval_mul, eval_C, eval_prod, corr_eval, base_read,
    localEval, Finset.prod_mul_distrib, ← mul_assoc]
  rw [Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := F)),
    Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Occ I))]
  simp


variable [DecidableEq F] [Fintype V] [Fintype T] [DecidableEq T]

abbrev count (I : F → Finset V) (T : Type) [Fintype T] (Q m M q : ℕ) :=
  Q * (low (Occ I) m q).card * (M+1) * Fintype.card (Fin m → T)

/-- Hermite recovery, followed by independent profile checks, yields a weighted
sum of products of sparse exponential sums. -/
theorem products (hm : 0 < m) {M q t : ℕ} (hM : Fintype.card (Occ I) * R ≤ M)
    (hQ : M < Q*(q+1)) (ht : ∀ j g, 2^(vol (D.part j) g) ≤ t)
    (ha : ∀ f x y, (∀ v ∈ I f, x v = y v) → A f x = A f y)
    (c b : V → ℝ) :
    ∃ a d, weighted V F A c b = SPS (count I T Q m M q) m t a d := by
  obtain ⟨k, hk⟩ := recover (low (Occ I) m q) (target D A) (fun j => term D j A) hQ
    (fun j x => target_sum D j A x)
    (fun j e x => (term_degree D j A e x).trans hM)
    (fun j e x he => term_high D j A q e x he)
  let U := Fin Q × ↥(low (Occ I) m q) × Fin (M+1) × (Fin m → T)
  let p (u : U) := D.part u.1
  let g₀ : Fin m := ⟨0,hm⟩
  let L (u : U) (g : Fin m) (x : V → Bool) :=
    if D.tag x = u.2.2.2 g then
      localEval D u.1 A u.2.1 g₀ u.2.2.1.val (k u.1 u.2.1 u.2.2.1) u.2.2.2 g x else 0
  have h (x : V → Bool) : (∏ f, A f x) = ∑ u, ∏ g, L u g (restrict (p u) g x) := by
    rw [← target_eval D A x (fun f y => ha f y x), hk]
    simp only [U, Fintype.sum_prod_type, p, L]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    rw [term_eval D j A e g₀]
    exact profile_product (lookup D j x)
      (fun w g => localEval D j A e g₀ i.val (k j e i) w g (restrict (D.part j) g x))
  have hu : Fintype.card U = count I T Q m M q := by simp [U, count, mul_assoc]
  rw [← hu]
  exact assemble p A L h (fun u => ht u.1) c b

end
end Thirteen.Contraction
