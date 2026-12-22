module

public import Thirteen.Sums.Rate
public import Thirteen.Sums.Realization
public import Thirteen.Sums.Classical
public import Thirteen.Integral.Main
public import Thirteen.Integral.Words

@[expose] public section

noncomputable section
namespace Thirteen
open scoped BigOperators

namespace Classic


/-- Realize the two excursions strictly below the final degree. -/
theorem odd_room {d Q L : ℕ} (h : 101*(Q+3)*(L+1) ≤ d) :
    ∃ a : ℕ, 100*(Q+3)*(L+1) ≤ a ∧ 3 < a ∧ Odd a ∧ a < d := by
  let k := (Q+3)*(L+1)
  have hk : 3 ≤ k := (by omega : 3 ≤ Q+3).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [mul_assoc] at h ⊢
  refine ⟨100*k+1,by omega,by omega,⟨50*k,by omega⟩,by omega⟩

/-- A monic integer primitive with no linear or constant term.
The first excursion uses odd degree. The final degree has either parity. -/
theorem explicit_bound (x : ℕ) (hx : 15 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+15)*x^2)) ≤ d) :
    ∃ N : ℕ, d^(2^(x-15)) < N ∧ ManyInteger d N := by
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := Alphabet.classical_budget hx hd
  obtain ⟨a,ha,hlo,ho,hhi⟩ := odd_room hcost
  obtain ⟨U,V,hU,hV,hUd,hVd,A,B,hA,hB,halt⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  obtain ⟨F,μ,hμ,hdeg,hcoeff,hflat,hp⟩ := realize_flat_words ho ha U V hU hV hUd hVd
    Z A B hz (Real.exp_pos _) hA hB halt
  exact ⟨R,hR,paired_integer hdeg hcoeff hlo ho hμ hflat hp hhi⟩

end Classic

namespace Robust

/-- All logarithms are natural. -/
theorem growth_rate :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) /
        Real.log (Real.log (Real.log d)) / (2:ℝ)^32) < (N:ℝ) ∧ ManyCycles d N := by
  have hb : 1 ≤ 15 := by decide
  refine ⟨Rate.start 15 1 15,hb.trans (Rate.above 15 1 hb).le,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Rate.at_degree hb hb le_rfl hd
  obtain ⟨N,hN,hM⟩ := explicit_bound x hx d hl
  simp only [Rate.gamma,pow_one] at hu
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

end Robust

namespace Classic

/-- All logarithms are natural. -/
theorem growth_rate :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) /
        Real.log (Real.log (Real.log d)) / (2:ℝ)^32) < (N:ℝ) ∧ ManyInteger d N := by
  have hb : 1 ≤ 15 := by decide
  refine ⟨Rate.start 15 1 15,hb.trans (Rate.above 15 1 hb).le,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Rate.at_degree hb hb le_rfl hd
  obtain ⟨N,hN,hM⟩ := explicit_bound x hx d hl
  simp only [Rate.gamma,pow_one] at hu
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩


/-- Even with integer coefficients, every polynomial bound fails. -/
theorem integer_negative_answer (C q : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ N : ℕ, C*(d:ℝ)^q < (N:ℝ) ∧ ManyInteger d N := by
  obtain ⟨p,hp⟩ := exists_nat_gt q
  obtain ⟨c,hc⟩ := exists_nat_gt C
  let x := p+16
  let e := 2^(x-15)
  have hx : 15 ≤ x := by unfold x; omega
  have he : p+1 ≤ e := by
    unfold e
    rw [show x-15 = p+1 by unfold x; omega]
    exact Nat.lt_two_pow_self.le
  let a := Alphabet.start x
  refine ⟨a+c+1,by omega,?_⟩
  intro d hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcd : C ≤ (d:ℝ) := hc.le.trans (by exact_mod_cast (by omega : c ≤ d))
  obtain ⟨N,hN,hM⟩ := explicit_bound x hx d (by omega : a ≤ d)
  have hr : (d:ℝ)^q ≤ (d:ℝ)^p := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hd' hp.le
  refine ⟨N,?_,hM⟩
  calc
    _ ≤ (d:ℝ)*(d:ℝ)^p := mul_le_mul hcd hr (by positivity) (by positivity)
    _ = (d:ℝ)^(p+1) := (pow_succ' _ _).symm
    _ ≤ (d:ℝ)^e := pow_le_pow_right₀ hd' he
    _ < _ := by exact_mod_cast hN

#print axioms integer_negative_answer
#print axioms growth_rate
#print axioms Robust.growth_rate

end Classic

end Thirteen
