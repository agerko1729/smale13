module

public import Thirteen.Tree.Main
public import Thirteen.Tree.Power
public import Thirteen.OneEven.Main

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven

set_option exponentiation.threshold 1024

theorem embeds : Tree.Embeds Count 1016 := by
  intro x B d hx hB hd ho
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := Tree.classical_budget hx hB (Tree.network hx)
  have hfit : (101*(Q+3)*(L+1))^1016 ≤ d := (Nat.pow_le_pow_left hcost _).trans hd
  obtain ⟨U,V,hU,hV,hUd,hVd,A,C,hA,hC,halt⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  exact ⟨R,hR,realize_two_words_explicit ho hfit U V hU hV hUd hVd Z A C hz (Real.exp_pos _) hA hC halt⟩

/-- A positive quadratic is enough as the only even term. -/
theorem growth_rate :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Odd d →
      ∃ n : ℕ, (d:ℝ)^(c*Real.sqrt (Real.log (Real.log d) /
        Real.log (Real.log (Real.log d)))) < (n:ℝ) ∧ Count d n := by
  exact Tree.rate_of_embeds (by decide : 0 < 1016) embeds

theorem rate_explicit {v d : ℕ} (hv : 1032 ≤ v) (hd : Tree.start (v+1) ≤ d) (ho : Odd d) :
    ∃ n : ℕ, (d:ℝ)^(Tree.gamma d / (2:ℝ)^45) < (n:ℝ) ∧ Count d n := by
  obtain ⟨x,B,hx,hB,hd',_,hr⟩ := Tree.transfer (by decide : 0 < 1016) hv hd
  obtain ⟨n,hn,hf⟩ := embeds (by omega) hB hd' ho
  have h₁ := (Tree.above (x := v+1) (by omega)).le.trans hd
  have h₂ : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨n,?_,hf⟩
  calc
    _ ≤ (d:ℝ)^(Tree.gamma d / ((2:ℝ)^35*1016)) := by
      apply Real.rpow_le_rpow_of_exponent_le h₂
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    _ ≤ (B:ℝ)^Tree.power x := by simpa only [Nat.cast_ofNat] using hr
    _ < _ := by exact_mod_cast hn

theorem negative_answer (C q : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Odd d →
      ∃ n : ℕ, C*(d:ℝ)^q < (n:ℝ) ∧ Count d n := by
  exact Tree.negative_of_embeds (by decide : 0 < 1016) embeds C q

#print axioms growth_rate
#print axioms negative_answer

end Thirteen.Classic.OneEven
