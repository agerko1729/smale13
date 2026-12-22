module

public import Thirteen.Gaussian.Statement
public import Thirteen.Tau.Roots
public import Thirteen.Graph.Main

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Polynomial

def gap (i j : ℕ) := i-j+(j-i)
def mass (i j : ℕ) : ℝ := if i=j then 0 else (1/4)^(gap i j)

theorem one_side (N : ℕ) : ∑ i : Fin N, (1/4:ℝ)^(i.val+1) ≤ 1/3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,zero_add,pow_one]
    simp_rw [pow_succ (1/4:ℝ) (_+1)]
    rw [← Finset.sum_mul]
    linarith

theorem mass_bound {N j : ℕ} (hj : j < N) :
    ∑ i : Fin N, mass i.val j ≤ (2 - (1/4:ℝ)^j)/3 := by
  induction N generalizing j with
  | zero => omega
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    cases j with
    | zero =>
      simp only [Fin.val_zero,Fin.val_succ,mass,gap,ite_true,pow_zero,zero_add,
        Nat.succ_ne_zero,ite_false,Nat.sub_zero,Nat.zero_sub,add_zero]
      linarith [one_side N]
    | succ j =>
      have hh (i : ℕ) : mass (i+1) (j+1) = mass i j := by simp [mass,gap]
      have he : mass 0 (j+1) = (1/4:ℝ)^(j+1) := by simp [mass,gap]
      simp only [Fin.val_zero,Fin.val_succ,he,hh,pow_succ]
      linarith [ih (by omega : j < N)]

theorem gap_le {i D : ℕ} (hi : i ≤ D) (j : ℕ) :
    D^2-i^2 + 2*j*i + gap i j ≤ D^2+j^2 := by
  have he := Nat.sub_add_cancel (Nat.pow_le_pow_left hi 2)
  have hl : gap i j ≤ (gap i j)^2 := by
    rcases Nat.eq_zero_or_pos (gap i j) with h|h
    · simp [h]
    · nlinarith
  rcases le_total i j with h|h
  · have hh : i + gap i j = j := by unfold gap; omega
    nlinarith only [he,hl,hh]
  · have hh : j + gap i j = i := by unfold gap; omega
    nlinarith only [he,hl,hh]

theorem term_le {i D : ℕ} (hi : i ≤ D) (j : ℕ) :
    (4:ℝ)^(D^2+j^2)*((if i=j then 1 else 0)-mass i j) ≤
      (-1)^(j+i)*4^(D^2-i^2+2*j*i) := by
  by_cases h : i=j
  · subst i
    have ht : Even (j+j) := ⟨j,rfl⟩
    have hd : D^2-j^2+2*j*j = D^2+j^2 := by
      have := Nat.sub_add_cancel (Nat.pow_le_pow_left hi 2)
      nlinarith
    simp [hd,mass,ht.neg_one_pow]
  have he : (4:ℝ)^(D^2-i^2+2*j*i) ≤ 4^(D^2+j^2)*(1/4:ℝ)^gap i j := by
    rw [one_div,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (gap_le hi j)
  simp only [mass,ite_eq_right h,zero_sub,mul_neg]
  rcases Graph.sign_cases (j+i) with hs|hs <;> rw [hs]
  · have : 0 < (4:ℝ)^(D^2-i^2+2*j*i) := by positivity
    linarith
  · linarith


theorem sample_sign (n j : ℕ) (hj : j < 2^n) :
    0 < (-1:ℝ)^j * (realPolynomial n).eval (16^j) := by
  let D := 2^n-1
  have hs : (∑ i : Fin (2^n), if i.val=j then (1:ℝ) else 0) = 1 := by
    simp only [show ∀ i : Fin (2^n), (i.val=j) = (i=⟨j,hj⟩) from
      fun i => propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩]
    simp
  have hm : ∑ i : Fin (2^n), mass i.val j < 1 := by
    have ht : 0 ≤ (1/4:ℝ)^j := by positivity
    linarith [mass_bound hj]
  calc
    0 < (4:ℝ)^(D^2+j^2)*(1-∑ i : Fin (2^n), mass i.val j) :=
      mul_pos (by positivity) (sub_pos.mpr hm)
    _ = ∑ i : Fin (2^n), (4:ℝ)^(D^2+j^2)*((if i.val=j then 1 else 0)-mass i.val j) := by
      rw [←Finset.mul_sum,Finset.sum_sub_distrib,hs]
    _ ≤ ∑ i : Fin (2^n), (-1:ℝ)^(j+i.val)*4^(D^2-i.val^2+2*j*i.val) :=
      Finset.sum_le_sum fun i _ => term_le (by unfold D; omega) j
    _ = _ := by
      simp only [realPolynomial,polynomial,Polynomial.map_sum,Polynomial.map_monomial,
        eval_finsetSum,eval_monomial,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = (-1:ℝ)^j * ((((-1:ℤ)^i.val * 4^(D^2-i.val^2) : ℤ) : ℝ) * (16^j)^i.val)
      push_cast
      rw [show (16:ℝ)=4^2 by norm_num,←pow_mul,←pow_mul,pow_add,pow_add]
      ring

theorem degree_bound (n : ℕ) : (realPolynomial n).natDegree ≤ 2^n-1 := by
  simp only [realPolynomial,polynomial,Polynomial.map_sum,Polynomial.map_monomial]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (by omega)



theorem simple (n : ℕ) (hn : 0 < n) : PositiveSimple n := by
  let D := 2^n-1
  have hD : 0 < D := by
    have : n < 2^n := Nat.lt_two_pow_self
    unfold D
    omega
  let f := realPolynomial n
  let x (i : Fin (D+1)) : ℝ := 16^i.val
  have ha : Alternates (fun i => f.eval (x i)) := by
    intro i
    have h₁ := sample_sign n i.val (by unfold D at i; omega)
    have h₂ := sample_sign n (i.val+1) (by unfold D at i; omega)
    rw [pow_succ (-1:ℝ)] at h₂
    change (realPolynomial n).eval (16^i.val) * (realPolynomial n).eval (16^(i.val+1)) < 0
    rcases Graph.sign_cases i.val with h|h <;> rw [h] at h₁ h₂
    · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hx : StrictMono x := fun _ _ h => pow_lt_pow_right₀ (by norm_num : (1:ℝ)<16) h
  obtain ⟨hf,hr⟩ := Tau.count_roots hD f x hx (fun i => by unfold x; positivity) ha
  have hg := Finset.card_filter_le f.roots.toFinset (fun u => 0 < u)
  have hnd := Multiset.toFinset_card_le f.roots
  have hdeg := card_roots' f
  have hmax : f.natDegree ≤ D := degree_bound n
  change f ≠ 0 ∧ f.natDegree = D ∧ f.roots.card = D ∧ f.roots.Nodup ∧ ∀ u ∈ f.roots, 0 < u
  refine ⟨hf,by omega,by omega,?_,?_⟩
  · have hd : f.roots.toFinset.card = f.roots.card := by omega
    change f.roots.dedup.card = _ at hd
    have he : f.roots.dedup = f.roots :=
      Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) hd.symm.le
    rw [← he]
    exact Multiset.nodup_dedup _
  · have h := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun u => 0 < u) f.roots.toFinset)
      (by omega)
    intro u hu
    have he := Multiset.mem_toFinset.mpr hu
    rw [← h] at he
    exact (Finset.mem_filter.mp he).2

end
end Thirteen.Gaussian
