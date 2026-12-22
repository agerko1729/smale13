module

public import Thirteen.Boolean
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

noncomputable section
namespace Thirteen.Contraction.Recovery
open scoped BigOperators
open Polynomial


theorem vanish {Q d : ℕ} (w : Fin Q → ℝ) (hinj : Function.Injective w)
    (P : Polynomial ℝ) (hdeg : P.natDegree < Q * d)
    (h : ∀ j, (X - C (w j))^d ∣ P) : P = 0 := by
  let f (j : Fin Q) := (X - C (w j))^d
  have hp : (∏ j, f j) ∣ P := Fintype.prod_dvd_of_coprime
    (fun _ _ hij => (pairwise_coprime_X_sub_C hinj hij).pow) h
  by_contra he
  have hn := natDegree_le_of_dvd hp he
  have hm (j : Fin Q) : (f j).Monic := (monic_X_sub_C _).pow _
  rw [natDegree_prod_of_monic _ _ (fun j _ => hm j)] at hn
  simp [f, natDegree_pow] at hn
  omega

theorem zero_of_samples {M : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ M)
    (h : ∀ i : Fin (M+1), P.eval (i.val:ℝ) = 0) : P = 0 := by
  refine vanish (d := 1) (fun i : Fin (M+1) => (i.val : ℝ)) ?_ P (by omega) ?_
  · intro i j he
    exact Fin.ext (Nat.cast_injective he)
  · intro i
    rw [pow_one, dvd_iff_isRoot]
    exact h i

variable {U : Type} [Fintype U]

def mix (x : U → ℝ) (p : U → Polynomial ℝ) : Polynomial ℝ :=
  ∑ i, C (x i) * p i

theorem mix_degree (x : U → ℝ) (p : U → Polynomial ℝ) {M : ℕ}
    (h : ∀ i, (p i).natDegree ≤ M) : (mix x p).natDegree ≤ M :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans (h i))

theorem mix_eval (x : U → ℝ) (p : U → Polynomial ℝ) (s : ℝ) :
    (mix x p).eval s = ∑ i, x i * (p i).eval s := by
  simp [mix, eval_finsetSum]

def pairing (p : U → ℝ) : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * p i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A common relation on all data is also a relation on the sought values. -/
theorem linear_recovery {W : Type} [Fintype W] [DecidableEq U]
    (d : W → U → ℝ) (v : U → ℝ)
    (h : ∀ x : U → ℝ, (∀ w, ∑ i, x i * d w i = 0) → (∑ i, x i * v i) = 0) :
    ∃ c : W → ℝ, ∀ i, v i = ∑ w, c w * d w i := by
  have hk : (⨅ w, (pairing (d w)).ker) ≤ (pairing v).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply h x
    intro w
    exact LinearMap.mem_ker.mp (show x ∈ (pairing (d w)).ker from
      (iInf_le (fun j => (pairing (d j)).ker) w) hx)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨c, fun i => ?_⟩
  let x (j : U) : ℝ := if i = j then 1 else 0
  have ht (y : U → ℝ) : pairing y x = y i := by
    simp [pairing, x, ite_mul]
  have he := congrArg (fun f : (U → ℝ) →ₗ[ℝ] ℝ => f x) hc.symm
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ht] using he

end Thirteen.Contraction.Recovery

namespace Thirteen.Contraction
open scoped BigOperators
open Polynomial Recovery

/-- A fixed linear combination of samples recovers the undeformed sum.
    Terms outside low vanish to sufficient order at each node. -/
theorem recover {S U : Type} [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    {Q M q : ℕ} (low : Finset S) (P : U → Polynomial ℝ)
    (term : Fin Q → S → U → Polynomial ℝ) (hQ : M < Q*(q+1))
    (hs : ∀ j x, P x = ∑ e, term j e x)
    (hd : ∀ j e x, (term j e x).natDegree ≤ M)
    (hh : ∀ (j : Fin Q) e x, e ∉ low →
      (Polynomial.X - Polynomial.C ((j.val:ℝ)+1))^(q+1) ∣ term j e x) :
    ∃ c : Fin Q → ↥low → Fin (M+1) → ℝ, ∀ x,
      (P x).eval 0 = ∑ j, ∑ e : ↥low, ∑ i : Fin (M+1),
        c j e i * (term j e x).eval (i.val:ℝ) := by
  let data := fun (w : Fin Q × ↥low × Fin (M+1)) (i : U) =>
    (term w.1 w.2.1 i).eval (w.2.2.val : ℝ)
  let v := fun i => (P i).eval 0
  have aux (x : U → ℝ) (hx : ∀ w, ∑ i, x i * data w i = 0) :
      ∑ i, x i * v i = 0 := by
    have hm (j : Fin Q) : mix x P = ∑ e, mix x (term j e) := by
      unfold mix
      simp_rw [hs j, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hb (j : Fin Q) (e : S) : (mix x (term j e)).natDegree ≤ M :=
      mix_degree _ _ (hd j e)
    have hQ' : 0 < Q := by
      by_contra he
      have : Q = 0 := by omega
      simp [this] at hQ
    have he : (mix x P).natDegree < Q * (q+1) := by
      rw [hm ⟨0,hQ'⟩]
      exact lt_of_le_of_lt
        (natDegree_sum_le_of_forall_le _ _ fun e _ => hb _ e) hQ
    have hi : Function.Injective (fun j : Fin Q => (j.val : ℝ) + 1) :=
      fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))
    have hz : mix x P = 0 := by
      apply vanish _ hi _ he
      intro j
      rw [hm j]
      refine Finset.dvd_sum fun e _ => ?_
      by_cases he : e ∈ low
      · have h : mix x (term j e) = 0 := by
          refine zero_of_samples _ (hb j e) fun k => ?_
          rw [mix_eval]
          exact hx (j,⟨e,he⟩,k)
        rw [h]
        exact dvd_zero _
      · exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hh j e i he) _
    unfold v
    rw [← mix_eval, hz, eval_zero]
  obtain ⟨c, hc⟩ := linear_recovery data v aux
  refine ⟨fun j e i => c (j,e,i), fun x => ?_⟩
  simpa only [v, data, Fintype.sum_prod_type] using hc x

end Thirteen.Contraction
