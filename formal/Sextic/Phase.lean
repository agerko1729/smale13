module

public import Sextic.PhasePersistence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# The phase profile for the omitted conjugate pair

Equation (3) of the shared-trace construction. On the reserved compact
phase interval we prove the exact count of simple zeros and its stability
under uniform perturbations of the function and its first derivative.
-/

noncomputable section

open Set

namespace Sextic

def phaseLeft (K : ℕ) : ℝ := Real.pi / (2 * K)

def phaseRight (K : ℕ) : ℝ := Real.pi - phaseLeft K

def phaseProfile (K : ℕ) (θ : ℝ) : ℝ := 4 * Real.sin (K * θ) * Real.sin θ

def phaseRoot (K : ℕ) (j : Fin (K - 1)) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * Real.pi / K

/-- The negative of the two conjugate contributions equals the sine product. -/
theorem phase_identity (K : ℕ) (θ : ℝ) :
    -2 * (Complex.exp ((((K : ℝ) + 1) * θ : ℝ) * Complex.I) *
      (1 - Complex.exp ((-2 * θ : ℝ) * Complex.I))).re = phaseProfile K θ := by
  have he :
      ((((K : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I + ((-2 * θ : ℝ) : ℂ) * Complex.I =
        (((K : ℝ) * θ - θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [mul_sub, mul_one, ← Complex.exp_add, he, Complex.sub_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, add_mul, one_mul,
    Real.cos_add, Real.cos_sub]
  unfold phaseProfile
  ring

theorem phase_hasDerivAt (K : ℕ) (θ : ℝ) :
    HasDerivAt (phaseProfile K)
      (4 * (Real.cos (K * θ) * K) * Real.sin θ +
        4 * Real.sin (K * θ) * Real.cos θ) θ := by
  unfold phaseProfile
  simpa only [mul_one] using
    ((((hasDerivAt_id' θ).const_mul (K : ℝ)).sin.const_mul 4).fun_mul
      (Real.hasDerivAt_sin θ))

theorem phase_continuous_deriv (K : ℕ) : Continuous (deriv (phaseProfile K)) := by
  rw [funext fun θ => (phase_hasDerivAt K θ).deriv]
  fun_prop

theorem phase_interval_subset {K : ℕ} (hK : 3 ≤ K) :
    Icc (phaseLeft K) (phaseRight K) ⊆ Ioo 0 Real.pi := by
  have hpos : 0 < phaseLeft K := by
    unfold phaseLeft
    positivity
  intro θ hθ
  exact ⟨hpos.trans_le hθ.1, hθ.2.trans_lt (sub_lt_self _ hpos)⟩

theorem phaseRoot_mul {K : ℕ} (hK : 3 ≤ K) (j : Fin (K - 1)) :
    (K : ℝ) * phaseRoot K j = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
  have h : (K : ℝ) ≠ 0 := by positivity
  unfold phaseRoot
  field_simp

theorem phaseRoot_injective {K : ℕ} (hK : 3 ≤ K) : Function.Injective (phaseRoot K) := by
  intro i j he
  have h := congrArg (fun x : ℝ => (K : ℝ) * x) he
  simp only [phaseRoot_mul hK] at h
  have h' := mul_right_cancel₀ Real.pi_ne_zero h
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective h'))

theorem phaseRoot_mem {K : ℕ} (hK : 3 ≤ K) (j : Fin (K - 1)) :
    phaseRoot K j ∈ Ioo (phaseLeft K) (phaseRight K) := by
  have hk : 0 < (K : ℝ) := by positivity
  have hleft : (K : ℝ) * phaseLeft K = Real.pi / 2 := by
    unfold phaseLeft
    field_simp
  have hj : j.val + 1 + 1 ≤ K := by omega
  have hj' : ((j.val + 1 : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast hj
  have h1 : 1 ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
  constructor
  · apply (mul_lt_mul_iff_right₀ hk).mp
    rw [phaseRoot_mul hK, hleft]
    nlinarith [Real.pi_pos]
  · apply (mul_lt_mul_iff_right₀ hk).mp
    rw [phaseRoot_mul hK, phaseRight, mul_sub, hleft]
    nlinarith [Real.pi_pos]

theorem phaseRoot_simple {K : ℕ} (hK : 3 ≤ K) (j : Fin (K - 1)) :
    phaseProfile K (phaseRoot K j) = 0 ∧ deriv (phaseProfile K) (phaseRoot K j) ≠ 0 := by
  have hs : Real.sin (K * phaseRoot K j) = 0 := by
    rw [phaseRoot_mul hK, Real.sin_nat_mul_pi]
  have hc : Real.cos (K * phaseRoot K j) ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs with h | h <;> rw [h] <;> norm_num
  have hp : 0 < Real.sin (phaseRoot K j) :=
    Real.sin_pos_of_mem_Ioo (phase_interval_subset hK (Ioo_subset_Icc_self (phaseRoot_mem hK j)))
  constructor
  · simp [phaseProfile, hs]
  · rw [(phase_hasDerivAt K _).deriv, hs, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc (by positivity))) hp.ne'

/-- There are no other zeros on the compact phase interval, even at its endpoints. -/
theorem phase_zero_mem_range {K : ℕ} (hK : 3 ≤ K) {θ : ℝ}
    (hθ : θ ∈ Icc (phaseLeft K) (phaseRight K)) (hz : phaseProfile K θ = 0) :
    θ ∈ range (phaseRoot K) := by
  have hk : 0 < (K : ℝ) := by positivity
  have hp := phase_interval_subset hK hθ
  have hs : Real.sin (K * θ) = 0 := by
    simpa [phaseProfile, (Real.sin_pos_of_mem_Ioo hp).ne'] using hz
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hnpos : 0 < (n : ℝ) := (mul_pos_iff_of_pos_right Real.pi_pos).mp
    (hn.symm ▸ mul_pos hk hp.1)
  have hnk : (n : ℝ) < K := (mul_lt_mul_iff_left₀ Real.pi_pos).mp
    (hn.trans_lt (mul_lt_mul_of_pos_left hp.2 hk))
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have hnK : n < (K : ℤ) := by exact_mod_cast hnk
  let j : Fin (K - 1) := ⟨n.toNat - 1, by omega⟩
  have hje : ((j.val + 1 : ℕ) : ℤ) = n := by
    change ((n.toNat - 1 + 1 : ℕ) : ℤ) = n
    omega
  have hj : ((j.val + 1 : ℕ) : ℝ) = n := by exact_mod_cast hje
  refine ⟨j, mul_left_cancel₀ hk.ne' ?_⟩
  rw [phaseRoot_mul hK, hj, hn]

/-- Exact persistence. The approximant has precisely the listed zeros on the
closed interval, and every one is interior and simple. -/
theorem phase_persistence_exact {K : ℕ} (hK : 3 ≤ K) :
    ∃ ε > 0, ∀ g : ℝ → ℝ,
      C1CloseOn (Icc (phaseLeft K) (phaseRight K)) (phaseProfile K) g ε →
        ∃ z : Fin (K - 1) → ℝ, Function.Injective z ∧
          (∀ j, z j ∈ Ioo (phaseLeft K) (phaseRight K) ∧ g (z j) = 0 ∧ deriv g (z j) ≠ 0) ∧
          (∀ x ∈ Icc (phaseLeft K) (phaseRight K), g x = 0 → x ∈ range z) := by
  rw [← interior_Icc]
  apply exact_simple_zeros_persistence isCompact_Icc
    (fun θ _ => (phase_hasDerivAt K θ).continuousAt.continuousWithinAt)
    (phaseRoot_injective hK)
  · intro j
    rw [interior_Icc]
    exact ⟨phaseRoot_mem hK j, phaseRoot_simple hK j⟩
  · exact fun _ => (phase_continuous_deriv K).continuousAt
  · exact fun _ hθ hz => phase_zero_mem_range hK hθ hz

/-- Lower-bound version of `phase_persistence_exact` for counting purposes. -/
theorem phase_persistence {K : ℕ} (hK : 3 ≤ K) :
    ∃ ε > 0, ∀ g : ℝ → ℝ,
      C1CloseOn (Icc (phaseLeft K) (phaseRight K)) (phaseProfile K) g ε →
        HasSimpleZeros (K - 1) (Ioo (phaseLeft K) (phaseRight K)) g := by
  obtain ⟨ε, hε, h⟩ := phase_persistence_exact hK
  refine ⟨ε, hε, ?_⟩
  intro g hg
  obtain ⟨z, hi, hz, _⟩ := h g hg
  exact ⟨z, hi, hz⟩

end Sextic
