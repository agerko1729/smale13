module

public import Thirteen.Alphabet.Assemble

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Polynomial Contraction
abbrev Rational : Subring ℝ := (Rat.castHom ℝ).range

theorem projection_exists : ∃ F : ℝ →ₗ[ℚ] ℚ, ∀ a : ℚ, F (a : ℝ) = a := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  exact ⟨g, fun a => DFunLike.congr_fun hg a⟩

def chooseRat : ℝ →ₗ[ℚ] ℚ := projection_exists.choose

@[simp] theorem chooseRat_cast (a : ℚ) : chooseRat (a : ℝ) = a := projection_exists.choose_spec a

theorem cast_mem (a : ℚ) : (a : ℝ) ∈ Rational := ⟨a, rfl⟩

theorem cast_choose {a : ℝ} (ha : a ∈ Rational) : (chooseRat a : ℝ) = a := by
  obtain ⟨b,rfl⟩ := ha
  exact congrArg (fun z : ℚ => (z:ℝ)) (chooseRat_cast b)

theorem choose_mul (a : ℝ) (b : ℚ) : chooseRat (a * (b : ℝ)) = chooseRat a * b := by
  rw [mul_comm,← Rat.smul_def,map_smul,smul_eq_mul,mul_comm]

def projected (R : ℕ) (p : Poly) : Poly :=
  ∑ i ∈ Finset.range (R+1), monomial i (chooseRat (p.coeff i) : ℝ)

theorem projected_degree (R : ℕ) (p : Poly) : (projected R p).natDegree ≤ R := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (by simpa using hi)

theorem projected_eval (R : ℕ) (p : Poly) (hp : p.natDegree ≤ R) (t : ℚ) :
    (projected R p).eval (t:ℝ) = (chooseRat (p.eval (t:ℝ)) : ℝ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),map_sum,Rat.cast_sum]
  simp only [projected,eval_finsetSum,eval_monomial,← Rat.cast_pow,choose_mul,Rat.cast_mul]

theorem projected_sum (R : ℕ) {G : Type} [Fintype G] (p : G → Poly) :
    projected R (∑ g, p g) = ∑ g, projected R (p g) := by
  simp only [projected,finsetSum_coeff,map_sum,Rat.cast_sum]
  rw [Finset.sum_comm]


variable {B T F : Type} {I : F → Finset B} {Q m R : ℕ} (D : Scheme I T Q m R)

def project : Scheme I T Q m R where
  part := D.part
  owner := D.owner
  tag := D.tag
  signal o x := projected R (D.signal o x)
  read j o w x := chooseRat (D.read j o w x)
  degree o x := projected_degree R _
  start o x := by
    have h := projected_eval R _ (D.degree o x) 0
    rw [Rat.cast_zero,D.start] at h
    exact h.trans (cast_choose (by cases x (idV I o) <;> simp [bit]))
  linear j o x := by
    rw [D.linear j o x,projected_sum]
  local_read j o x := by
    have h := projected_eval R _ (D.degree o x) (j.val+1)
    simp only [Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at h
    rw [h,D.local_read]

theorem project_eval (o : Occ I) (x : B → Bool) (v : ℕ) :
    ((project D).signal o x).eval (v:ℝ) ∈ Rational := by
  have h := projected_eval R _ (D.degree o x) (v:ℚ)
  rw [Rat.cast_natCast] at h
  exact h.symm ▸ cast_mem _

theorem project_shift (j : Fin Q) (o : Occ I) (x : B → Bool) (v : ℕ) :
    (shift (project D) j o x).eval (v:ℝ) ∈ Rational := by
  rw [shift,eval_sub,eval_C,show node j = ((j.val+1:ℕ):ℝ) by simp [node]]
  exact Rational.sub_mem (project_eval D o x v) (project_eval D o x _)

end
end Thirteen.Gaussian
