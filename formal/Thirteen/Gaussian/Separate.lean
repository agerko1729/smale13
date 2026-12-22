module

public import Thirteen.Gaussian.Project

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Alphabet
open Contraction (Scheme Occ Sel low node vol restrict profile_product recover)

variable {V B F T : Type} [DecidableEq B] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T] {I : F → Finset B} {Q m R w : ℕ}
  (p : Pack V B w) (D : Scheme I T Q m R) (A : F → (V → Bool) → ℚ)

def realTable (f : F) (x : V → Bool) : ℝ := A f x

omit [DecidableEq F] [Fintype T] [DecidableEq T] in
theorem local_mem (j : Fin Q) (e : Sel I (m*2^w)) (g₀ : Fin m) (v : ℕ)
    (a : Fin m → Label w → T) (g : Fin m) (z : Label w → B → Bool) :
    localEval p (project D) j (realTable A) e g₀ v 1 a g z ∈ Rational := by
  unfold localEval
  rw [ite_self,one_mul]
  apply Rational.mul_mem
  · apply Rational.prod_mem
    intro f _
    split_ifs
    · apply Rational.sum_mem
      intro y _
      apply Rational.mul_mem (cast_mem _)
      apply Rational.prod_mem
      intro b _
      unfold base
      cases e ⟨f,b⟩
      · exact cast_mem _
      · simp only
        split_ifs <;> simp
    · exact Rational.one_mem
  · apply Rational.prod_mem
    intro o _
    unfold localCorr
    cases e o
    · exact Rational.one_mem
    · simp only
      split_ifs
      · exact project_shift D j o _ v
      · exact Rational.one_mem


variable [Fintype V] [DecidableEq V]

/-- All data are rational except the linear recovery weights.
After separating the local factors, project those weights as well. -/
theorem separate (hm : 0 < m) {M q t : ℕ} (hM : Fintype.card (Occ I) * R ≤ M)
    (hQ : M < Q*(q+1)) (ht : ∀ j g, 2^(vol (D.part j ∘ p.block) g) ≤ t)
    (ha : ∀ f x y, (∀ v, p.block v ∈ I f → x v = y v) → A f x = A f y) :
    let k := count I T w Q m M q
    ∃ (P : Fin k → V → Fin m) (F : Fin k → Fin m → (V → Bool) → ℚ),
      (∀ i g, 2^(vol (P i) g) ≤ t) ∧
      ∀ x, (∏ f, A f x) = ∑ i, ∏ g, F i g (restrict (P i) g x) := by
  let H := project D
  let C := realTable A
  obtain ⟨k, hk⟩ := recover (low (Occ I) (m*2^w) q) (target p H C) (fun j => term p H j C) hQ
    (fun j x => target_sum p H j C x)
    (fun j e x => (term_degree p H j C e x).trans hM)
    (fun j e x he => term_high p H j C q e x he)
  let U := Fin Q × ↥(low (Occ I) (m*2^w) q) × Fin (M+1) × (Fin m → Label w → T)
  let part (u : U) := H.part u.1 ∘ p.block
  let g₀ : Fin m := ⟨0,hm⟩
  let L (u : U) (g : Fin m) (x : V → Bool) :=
    if lookup p H u.1 x g = u.2.2.2 g then
      localEval p H u.1 C u.2.1 g₀ u.2.2.1.val 1 u.2.2.2 g
        (feature p (H.part u.1) g x) else 0
  let K (u : U) := k u.1 u.2.1 u.2.2.1
  have h (x : V → Bool) : (∏ f, C f x) = ∑ u, K u * ∏ g, L u g (restrict (part u) g x) := by
    rw [← target_eval p H C x (fun f y hy => congrArg (fun t : ℚ => (t:ℝ)) (ha f y x hy)), hk]
    simp only [U, Fintype.sum_prod_type, part, L,K]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    have he := term_eval p H j C e g₀ (i.val:ℝ) 1 x
    rw [one_mul] at he
    rw [he,← Finset.mul_sum]
    apply congrArg (k j e i * ·)
    have hg (g : Fin m) :
        feature p (H.part j) g (restrict (H.part j ∘ p.block) g x) =
          feature p (H.part j) g x := funext (feature_restrict p (H.part j) g x)
    have hl (g : Fin m) :
        lookup p H j (restrict (H.part j ∘ p.block) g x) g =
          lookup p H j x g := by funext y; simp only [lookup, hg]
    simp only [hl, hg]
    exact profile_product (lookup p H j x)
      (fun w g => localEval p H j C e g₀ i.val 1 w g (feature p (H.part j) g x))
  have hu : Fintype.card U = count I T w Q m M q := by simp [U, count, mul_assoc]

  let l (u : U) (g : Fin m) (x : V → Bool) := chooseRat (L u g x)
  have hl (u : U) (g : Fin m) (x : V → Bool) : (l u g x : ℝ) = L u g x := by
    apply cast_choose
    unfold L
    split_ifs
    · exact local_mem p D A _ _ _ _ _ _ _
    · exact Rational.zero_mem
  let Y (u : U) (g : Fin m) (x : V → Bool) := (if g=g₀ then chooseRat (K u) else 1)*l u g x
  have hh (x : V → Bool) : (∏ f, A f x) = ∑ u, ∏ g, Y u g (restrict (part u) g x) := by
    have he := congrArg chooseRat (h x)
    simp only [C, realTable, ← hl, ← Rat.cast_prod, map_sum, chooseRat_cast, choose_mul] at he
    simp only [Y, Finset.prod_mul_distrib]
    simpa using he
  let e := Fintype.equivFinOfCardEq hu
  refine ⟨part ∘ e.symm, Y ∘ e.symm, fun i => ht (e.symm i).1, fun x => ?_⟩
  rw [hh]
  apply Fintype.sum_equiv e
  simp

end
end Thirteen.Gaussian
