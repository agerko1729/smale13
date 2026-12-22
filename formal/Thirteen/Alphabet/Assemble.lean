module

public import Thirteen.Alphabet.Read
public import Thirteen.Sums.Rates

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section


open Polynomial
open Contraction (Scheme Poly Occ node shift Sel low restrict vol recover profile_product
  assembleZ slope)

variable {V B F T : Type} {I : F → Finset B} {Q m R w : ℕ}
  (p : Pack V B w) (D : Scheme I T Q m R) (j : Fin Q)

def lookup (x : V → Bool) (g : Fin m) (l : Label w) :=
  D.tag (feature p (D.part j) g x l)

variable [DecidableEq B] (A : F → (V → Bool) → ℝ) (e : Sel I (m*2^w))

def localBase (a : Fin m → Label w → T) (z : Label w → B → Bool) (f : F) :=
  ∑ y : Arg w I f, coeff p A f y * ∏ v,
    base (D.read j ⟨f,v⟩ (fun g => a g (y v)) (z (y v))) (y v) (e ⟨f,v⟩)

theorem base_read (x : V → Bool) (f : F) :
    baseTerm p D j A e x f =
      localBase p D j A e (lookup p D j x) (feature p (D.part j) (D.owner j f) x) f := by
  simp only [baseTerm, basis, wire, D.local_read, localBase]
  rfl

def localCorr (v : ℝ) (o : Occ I) (g : Fin m) (z : Label w → B → Bool) :=
  match e o with
  | none => 1
  | some k => if (dest m w k).1 = g then (shift D j o (z (dest m w k).2)).eval v else 1

omit [DecidableEq B] in
theorem corr_eval (x : V → Bool) (o : Occ I) (v : ℝ) :
    (corr p D j o x (e o)).eval v =
    ∏ g, localCorr D j e v o g (feature p (D.part j) g x) := by
  unfold localCorr
  cases e o <;> simp [corr]

variable [Fintype F]

def localEval (g₀ : Fin m) (v c : ℝ) (a : Fin m → Label w → T)
    (g : Fin m) (z : Label w → B → Bool) :=
  (if g = g₀ then c else 1) *
  (∏ f, if D.owner j f = g then localBase p D j A e a z f else 1) *
  ∏ o, localCorr D j e v o g z

theorem term_eval (g₀ : Fin m) (v c : ℝ) (x : V → Bool) :
    c * (term p D j A e x).eval v =
    ∏ g, localEval p D j A e g₀ v c (lookup p D j x) g (feature p (D.part j) g x) := by
  simp only [term, eval_mul, eval_C, eval_prod, corr_eval, base_read,
    localEval, Finset.prod_mul_distrib, ← mul_assoc]
  rw [Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := F)),
    Finset.prod_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Occ I))]
  simp

variable [DecidableEq F] [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

abbrev count (I : F → Finset B) (T : Type) [Fintype T] (w Q m M q : ℕ) :=
  Q * (low (Occ I) (m*2^w) q).card * (M+1) * Fintype.card (Fin m → Label w → T)

/-- Applying Hermite recovery to packed signals preserves raw assignment weights. -/
theorem productsZ {Z : ℝ → Prop} (hm : 0 < m) {M q t : ℕ} (hM : Fintype.card (Occ I) * R ≤ M)
    (hQ : M < Q*(q+1)) (ht : ∀ j g, 2^(vol (D.part j ∘ p.block) g) ≤ t)
    (ha : ∀ f x y, (∀ v, p.block v ∈ I f → x v = y v) → A f x = A f y)
    (c b : V → ℝ) (hz : Z 0) (hr : ∀ x, Z (slope b x)) :
    ∃ a d : Fin (count I T w Q m M q) → Fin m → Fin t → ℝ,
      (∀ i g l, Z (d i g l)) ∧ weighted V F A c b = SPS (count I T w Q m M q) m t a d := by
  obtain ⟨k, hk⟩ := recover (low (Occ I) (m*2^w) q) (target p D A) (fun j => term p D j A) hQ
    (fun j x => target_sum p D j A x)
    (fun j e x => (term_degree p D j A e x).trans hM)
    (fun j e x he => term_high p D j A q e x he)
  let U := Fin Q × ↥(low (Occ I) (m*2^w) q) × Fin (M+1) × (Fin m → Label w → T)
  let part (u : U) := D.part u.1 ∘ p.block
  let g₀ : Fin m := ⟨0,hm⟩
  let L (u : U) (g : Fin m) (x : V → Bool) :=
    if lookup p D u.1 x g = u.2.2.2 g then
      localEval p D u.1 A u.2.1 g₀ u.2.2.1.val (k u.1 u.2.1 u.2.2.1) u.2.2.2 g
        (feature p (D.part u.1) g x) else 0
  have h (x : V → Bool) : (∏ f, A f x) = ∑ u, ∏ g, L u g (restrict (part u) g x) := by
    rw [← target_eval p D A x (fun f y => ha f y x), hk]
    simp only [U, Fintype.sum_prod_type, part, L]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    rw [term_eval p D j A e g₀]
    have hg (g : Fin m) :
        feature p (D.part j) g (restrict (D.part j ∘ p.block) g x) =
          feature p (D.part j) g x := funext (feature_restrict p (D.part j) g x)
    have hl (g : Fin m) :
        lookup p D j (restrict (D.part j ∘ p.block) g x) g =
          lookup p D j x g := by funext y; simp only [lookup, hg]
    simp only [hl, hg]
    exact profile_product (lookup p D j x)
      (fun w g => localEval p D j A e g₀ i.val (k j e i) w g (feature p (D.part j) g x))
  have hu : Fintype.card U = count I T w Q m M q := by simp [U, count, mul_assoc]
  rw [← hu]
  exact assembleZ part A L h (fun u => ht u.1) c b hz hr

end
end Thirteen.Alphabet
