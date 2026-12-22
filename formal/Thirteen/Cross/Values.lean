module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators
open Polynomial

variable {A : Type} [CommRing A]

/-- A polynomial inverse to 1-tz through order m in z. -/
def geo (t : A) (m : ℕ) : Polynomial A :=
  ∑ j ∈ Finset.range (m+1), C (t^j) * X^j

theorem geo_coeff (t : A) (m p : ℕ) :
    (geo t m).coeff p = if p ≤ m then t^p else 0 := by
  simp only [geo,finsetSum_coeff,coeff_C_mul_X_pow]
  simp

def profile (t : A) (m k : ℕ) : Polynomial A :=
  (1-X)^k * (geo t m)^(k+2)

/-- The finite generating polynomial at a positive pair of indices. -/
def R : ℕ → ℕ → Polynomial ℝ
  | 0,_ => 0
  | _+1,0 => 0
  | k+1,p+1 => C ((k+1:ℕ):ℝ) * (1-X) * (profile (X : Polynomial ℝ) p k).coeff p

theorem R_one (k q : ℕ) : (R k q).eval 1 = 0 := by
  cases k <;> cases q <;> simp [R]

private def Graded (u : Polynomial (Polynomial ℝ)) : Prop :=
  ∀ i, (u.coeff i).natDegree ≤ i

private theorem Graded.mul {u v : Polynomial (Polynomial ℝ)} (hu : Graded u) (hv : Graded v) :
    Graded (u*v) := by
  intro p
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro z hz
  exact natDegree_mul_le.trans ((Nat.add_le_add (hu _) (hv _)).trans_eq
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hz))

private theorem Graded.one : Graded 1 := by
  intro p
  rw [coeff_one]
  split <;> simp

private theorem Graded.sub_X : Graded (1-X) := by
  intro p
  rw [coeff_sub,coeff_X]
  apply (natDegree_sub_le _ _).trans
  apply max_le (Graded.one _)
  split <;> simp

private theorem Graded.pow {u : Polynomial (Polynomial ℝ)} (hu : Graded u) (k : ℕ) :
    Graded (u^k) := by
  induction k with
  | zero => simpa using Graded.one
  | succ k ih => rw [pow_succ]; exact ih.mul hu

private theorem Graded.geom (m : ℕ) : Graded (geo X m) := by
  intro p
  rw [geo_coeff]
  split <;> simp

theorem R_degree (k q : ℕ) : (R k q).natDegree ≤ q := by
  cases k with
  | zero => simp [R]
  | succ k =>
    cases q with
    | zero => simp [R]
    | succ p =>
      have ht : ((profile (X : Polynomial ℝ) p k).coeff p).natDegree ≤ p :=
        ((Graded.sub_X.pow k).mul ((Graded.geom p).pow (k+2))) p
      have hc : (C ((k+1:ℕ):ℝ) * (1-X)).natDegree ≤ 1 := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
        simp
      rw [R]
      exact natDegree_mul_le.trans ((Nat.add_le_add hc ht).trans_eq (add_comm _ _))

end Thirteen.Cross
