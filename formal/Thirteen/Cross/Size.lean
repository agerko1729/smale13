module

public import Thirteen.Cross.Ports
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

open Polynomial Finset
abbrev RingP := Polynomial ℝ

variable {U A : Type} [DecidableEq A]

theorem mem_product (T : Submodule ℝ (U → ℝ)) (K : RingP) (f : U → RingP)
    (j k : ℕ) (hk : X^k ∣ K)
    (h : ∀ i, k+i ≤ j → (fun u => (f u).coeff i) ∈ T) :
    (fun u => (K * f u).coeff j) ∈ T := by
  have he : (fun u => (K * f u).coeff j) =
      ∑ a ∈ antidiagonal j, K.coeff a.1 • (fun u => (f u).coeff a.2) := by
    ext u
    simp [coeff_mul]
  rw [he]
  apply T.sum_mem
  intro a ha
  have hp := Finset.mem_antidiagonal.mp ha
  by_cases hh : a.1 < k
  · rw [(X_pow_dvd_iff.mp hk) _ hh, zero_smul]
    exact T.zero_mem
  · exact T.smul_mem _ (h _ (by omega))

theorem mem_pick (T : Submodule ℝ (U → ℝ)) (a : Multiset A)
    (f : A → Multiset A → U → RingP) (j : ℕ)
    (h : ∀ x v, x ::ₘ v = a → (fun u => (f x v u).coeff j) ∈ T) :
    (fun u => (pick a (fun x v => f x v u)).coeff j) ∈ T := by
  have he : (fun u => (pick a (fun x v => f x v u)).coeff j) =
      pick a (fun x v u => (f x v u).coeff j) := by
    ext u
    rw [pick_apply (fun p : RingP => p.coeff j) (by simp) (by simp),
      pick_apply (fun f : U → ℝ => f u) rfl (fun _ _ => rfl)]
  rw [he]
  exact pick_mem a _ (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) h

theorem mem_sum {B : Type} [Fintype B] (T : Submodule ℝ (U → ℝ))
    (f : B → U → RingP) (j : ℕ)
    (h : ∀ x, (fun u => (f x u).coeff j) ∈ T) :
    (fun u => (∑ x, f x u).coeff j) ∈ T := by
  have he : (fun u => (∑ x, f x u).coeff j) =
      ∑ x, (fun u => (f x u).coeff j) := by
    ext u
    simp
  rw [he]
  exact T.sum_mem (fun x _ => h x)

abbrev Branch (L : ℕ) := Fin (L+1) × Fin (L+1)

def move (L : ℕ) : Fin ((L+1)^2) ≃ Branch L :=
  (Fintype.equivFinOfCardEq (α := Branch L) (by simp [Branch, pow_two])).symm

def liftGrade (p : Multiset ℕ) {L : ℕ} (h : p.sum ≤ L) (h0 : 0 ∉ p) : P L where
  parts := p + Multiset.replicate (L-p.sum) 1
  parts_pos := by
    intro i hi
    by_contra hn
    have : i=0 := by omega
    subst i
    simp [h0, Multiset.mem_replicate] at hi
  parts_sum := by simp [Multiset.sum_replicate, h]

def peel {L : ℕ} (i : ℕ) (p : P L) : Multiset ℕ :=
  p.parts - Multiset.replicate (L-i) 1

@[simp] theorem peel_lift (p : Multiset ℕ) {L : ℕ} (h : p.sum ≤ L) (h0 : 0 ∉ p) :
    peel p.sum (liftGrade p h h0) = p := by simp [peel, liftGrade]

variable (F G : A → A → RingP) (Y : ℕ → A → RingP)

def output (L : ℕ) (p : Fin ((L+1)^2) × P L) (b : Multiset A) : ℝ :=
  (portSum F G Y 0 b (peel ((move L p.1).1.val) p.2)).coeff (move L p.1).2.val

def modes (L : ℕ) : Submodule ℝ (Multiset A → ℝ) :=
  Submodule.span ℝ (Set.range (output F G Y L))

theorem mem_initial (p : Multiset ℕ) (L i : ℕ) (h0 : 0 ∉ p) (h : i + p.sum ≤ L) :
    (fun b => (portSum F G Y 0 b p).coeff i) ∈ modes F G Y L := by
  apply Submodule.subset_span
  let x : Branch L := (⟨p.sum, by omega⟩, ⟨i, by omega⟩)
  refine ⟨((move L).symm x, liftGrade p (by omega) h0), ?_⟩
  ext b
  simp [output, x]

variable (hF : ∀ a b, F a b = F b a)
include hF

theorem mem_modes {B : Type} [Fintype B] (q : B → ℕ) (hq : ∀ k, 0 < q k)
    (W : B → A → RingP) (hw : ∀ k x, X^(q k) ∣ W k x)
    (hG : ∀ x y, G x y = ∑ k, W k x * Y (q k) y)
    (L : ℕ) (a : Multiset A) (p : Multiset ℕ) (i : ℕ)
    (h0 : 0 ∉ p) (h : i + p.sum ≤ L) :
    (fun b => (portSum F G Y a b p).coeff i) ∈ modes F G Y L := by
  generalize he : a.card = n
  induction n using Nat.strong_induction_on generalizing a p i with
  | h n ih =>
    induction a using Multiset.induction_on with
    | empty => exact mem_initial F G Y p L i h0 h
    | cons x a _ =>
      have ha : a.card < n := by rw [← he, Multiset.card_cons]; omega
      simp_rw [left_modes F G Y hF q W hG, coeff_add]
      apply (modes F G Y L).add_mem
      · apply mem_pick
        intro z u hu
        apply mem_product _ _ _ _ 0 (by simp)
        intro j hj
        exact ih u.card (by rw [← hu, Multiset.card_cons] at ha; omega)
          u p j h0 (by omega) rfl
      · apply mem_sum
        intro k
        apply mem_product _ _ _ _ (q k) (hw k x)
        intro j hj
        exact ih a.card ha a (q k ::ₘ p) j
          (by simp [h0, (hq k).ne]) (by simp only [Multiset.sum_cons]; omega) rfl

def approx {B : Type} [Fintype B] (q : B → ℕ) (W : B → A → RingP)
    (Y : ℕ → A → RingP) (x y : A) : RingP :=
  ∑ k, W k x * Y (q k) y

theorem rank_factor {B : Type} [Fintype B] (q : B → ℕ) (hq : ∀ k, 0 < q k)
    (W : B → A → RingP) (hw : ∀ k x, X^(q k) ∣ W k x) (L : ℕ)
    (hG : ∀ x y, X^(L+1) ∣ G x y - approx q W Y x y)
    {m n : ℕ} (lbl : P m → P n → Multiset A) :
    Nonempty (Factor m n L (fun a b c d =>
      (matchSum (joint F G) (together (lbl a b) (lbl c d))).coeff L)) := by
  let H := approx q W Y
  have hH (x y : A ⊕ A) : X^(L+1) ∣ joint F G x y - joint F H x y := by
    rcases x with x|x <;> rcases y with y|y <;>
      first | exact hG _ _ | simp only [joint, sub_self, dvd_zero]
  have hs (a b : Multiset A) :
      (matchSum (joint F G) (together a b)).coeff L = (portSum F H Y a b 0).coeff L := by
    rw [port_empty F H Y hF]
    have hh := match_dvd (joint F G) (joint F H) (joint_symm hF G) _
      (joint_symm hF H) hH (together a b)
    simpa only [coeff_sub, sub_eq_zero] using X_pow_dvd_iff.mp hh L (by omega)
  have he (a : Multiset A) := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_modes F H Y hF q hq W hw (fun _ _ => rfl) L a 0 L (by simp) (by simp))
  choose c hc using he
  refine ⟨⟨fun i p a b => c (lbl a b) (i,p),
    fun i p a b => output F H Y L (i,p) (lbl a b), ?_⟩⟩
  intro a b d e
  rw [hs]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    using congrFun (hc (lbl a b)) (lbl d e)

end Thirteen.Cross
