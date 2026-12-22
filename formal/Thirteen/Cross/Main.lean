module

public import Thirteen.Cross.Color
public import Thirteen.Cross.Kernel

@[expose] public section

noncomputable section
namespace Thirteen.Cross
open scoped BigOperators

open Polynomial

def amp (k : ℕ) : Mode → RingP
  | .inl p => if k=p then C (k:ℝ) else 0
  | .inr q => R k q

def tick {D : ℕ} (i : Fin D) : ℕ := i.val+1

def input {D : ℕ} (i : Fin D) (x : Mode) : RingP :=
  X^(tick i) * C ((tick i:ℝ)⁻¹) * amp (tick i) x

theorem input_dvd {D : ℕ} (i : Fin D) (x : Mode) : X^(tick i) ∣ input i x :=
  ⟨_, mul_assoc _ _ _⟩

theorem input_first {D : ℕ} (i : Fin D) (p : ℕ) :
    input i (.inl p) = if tick i = p then X^p else 0 := by
  have : (tick i : ℝ) ≠ 0 := by unfold tick; exact_mod_cast Nat.succ_ne_zero i.val
  unfold input amp
  by_cases h : tick i=p
  · subst p
    simp only [ite_true, mul_assoc, ← C_mul, inv_mul_cancel₀ this, map_one, mul_one]
  · simp [h]

theorem vert_first (p : ℕ) (y : Mode) :
    vertical (.inl p) y = X^p * amp p y := by
  cases y with
  | inl q => simp [vertical, line, amp, mul_comm]
  | inr q => rfl

theorem approx_first (D p : ℕ) (y : Mode) :
    X^(D+1) ∣ vertical (.inl p) y - approx (@tick D) input amp (.inl p) y := by
  rw [vert_first]
  unfold approx
  simp_rw [input_first]
  by_cases h : 0 < p ∧ p ≤ D
  · let i : Fin D := ⟨p-1, by omega⟩
    have hi : tick i=p := by unfold tick i; dsimp; omega
    have hk (k : Fin D) : tick k=p ↔ k=i := by
      rw [← hi]; simp [tick, Fin.ext_iff]
    simp [hk, hi]
  · have hk (k : Fin D) : tick k ≠ p := by unfold tick; have := k.isLt; omega
    simp only [hk, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero]
    rcases show p=0 ∨ D+1 ≤ p by omega with he|he
    · subst p
      cases y <;> simp [amp, R]
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _

theorem approx_symm (D : ℕ) (x y : Mode) :
    approx (@tick D) input amp x y = approx (@tick D) input amp y x := by
  unfold approx input
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem modes_match (D : ℕ) (x y : Mode) :
    X^(D+1) ∣ vertical x y - approx (@tick D) input amp x y := by
  cases x with
  | inl p => exact approx_first _ _ _
  | inr q =>
    cases y with
    | inl p =>
      rw [approx_symm]
      exact approx_first D p (.inr q)
    | inr r => exact R_orth D q r

theorem row_rank (m n i : ℕ) : Nonempty (Factor m n i (fun a b c d =>
    (numerator a b c d).coeff i)) :=
  rank_factor horizontal vertical amp horizontal_symm (@tick i)
    (fun _ => Nat.zero_lt_succ _) input input_dvd i (modes_match i) lbl

theorem Factor.scale {m n L : ℕ} {f : P m → P n → P m → P n → ℝ}
    (h : Nonempty (Factor m n L f)) (l r : P m → P n → ℝ) :
    Nonempty (Factor m n L (fun a b c d => f a b c d * l a b * r c d)) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨fun i p a b => F.left i p a b * l a b,
    fun i p c d => F.right i p c d * r c d, ?_⟩⟩
  intro a b c d
  rw [← F.eqn]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ac_rfl

def piece (m n i : ℕ) (a : P m) (b : P n) (c : P m) (d : P n) : ℝ :=
  (numerator a b c d).coeff i * (normLabel a)⁻¹ * (normLabel b)⁻¹

theorem piece_row (m n i : ℕ) : Nonempty (Factor m n i (piece m n i)) := by
  have h := Factor.scale (row_rank m n i)
    (fun a b => (normLabel a)⁻¹ * (normLabel b)⁻¹) (fun _ _ => 1)
  simp only [mul_one, ← mul_assoc] at h
  exact h

theorem piece_col (m n i : ℕ) (hi : i ≤ 2*(m+n)) :
    Nonempty (Factor m n (2*(m+n)-i) (fun a b c d => piece m n i a d c b)) := by
  have h := Factor.scale (row_rank m n (2*(m+n)-i))
    (fun a _ => (normLabel a)⁻¹) (fun _ d => (normLabel d)⁻¹)
  have he (a c : P m) (b d : P n) :
      (numerator a d c b).coeff i = (numerator a b c d).coeff (2*(m+n)-i) := by
    rw [← numerator_flip a b c d, coeff_reflect, revAt_le hi]
  simpa only [piece, he] using h

theorem piece_eqn (m n : ℕ) (a : P m) (b : P n) (c : P m) (d : P n) :
    ∑ i : Fin (2*(m+n)+1), piece m n i a b c d = if a=c ∧ b=d then 1 else 0 := by
  have hn := eval_eq_sum_range' (Nat.lt_succ_of_le (numerator_bound a b c d)) (1:ℝ)
  rw [numerator_one] at hn
  simp only [one_pow, mul_one] at hn
  simp only [piece, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range, ← hn]
  split
  · rw [mul_right_comm (normLabel a), mul_inv_cancel₀ (normLabel_pos a).ne', one_mul,
      mul_inv_cancel₀ (normLabel_pos b).ne']
  · simp

/-- The two energies for a chosen rectangle always sum to twice the original total. -/
theorem cross (m n : ℕ) : Nonempty (Crossing m n) :=
  ⟨{ card := 2*(m+n)+1
     small := by
       calc
         2*(m+n)+1 ≤ 2*(m+n+1) := by omega
         _ ≤ (2*(m+n+1))^4 := Nat.le_self_pow (by decide) _
     piece := fun i => piece m n i.val
     eqn := piece_eqn m n
     r := fun i => i.val
     t := fun i => 2*(m+n)-i.val
     bound := fun i => by have := i.isLt; omega
     row := fun i => piece_row m n i.val
     col := fun i => piece_col m n i.val (by have := i.isLt; omega) }⟩

#print axioms cross

end Thirteen.Cross
