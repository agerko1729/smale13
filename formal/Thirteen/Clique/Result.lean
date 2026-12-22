module

public import Thirteen.Clique.Apply
public import Thirteen.Tree.Power
public import Thirteen.OneEven.Main

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators



set_option exponentiation.threshold 4096

theorem extra {x B d : ℕ} (hx : 40 ≤ x) (hB : start x ≤ B) (hd : B^1016 ≤ d) (ho : Odd d) :
    ∃ n : ℕ, B^power x < n ∧ Classic.OneEven.Count d n := by
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := classical_budget hx hB available
  have hfit : (101*(Q+3)*(L+1))^1016 ≤ d := (Nat.pow_le_pow_left hcost _).trans hd
  obtain ⟨U,V,hU,hV,hUd,hVd,A,C,hA,hC,halt⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  exact ⟨R,hR,Classic.OneEven.realize_two_words_explicit ho hfit U V hU hV hUd hVd
    Z A C hz (Real.exp_pos _) hA hC halt⟩

theorem pay (x : ℕ) : start x ^ 1016 ≤ start (x+1) := by
  let m := 4^(x+6)
  have hm : 10 ≤ m := by
    apply le_trans (by decide : 10 ≤ 4^2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 1016 ≤ 2^m := (by decide : 1016 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) hm)
  have he : m+m ≤ 4^(x+1+6) := by rw [show x+1+6=x+6+1 by omega,pow_succ]; unfold m; omega
  change (2^(2^m))^1016 ≤ _
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^m * 2^m := Nat.mul_le_mul_left _ hl
    _ = 2^(m+m) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem restricted {x d : ℕ} (hx : 46 ≤ x) (hd : start x ≤ d) (ho : Odd d) :
    ∃ n : ℕ, d^(2^(x-46)) < n ∧ Classic.OneEven.Count d n := by
  let a := x-1
  have hxa : a+1 = x := by unfold a; omega
  have ha : 2 ≤ start a := Nat.le_self_pow (by positivity) _
  have ht : (start a)^1016 ≤ d := by rw [←hxa] at hd; exact (pay a).trans hd
  obtain ⟨B,hB,hBp,hdB⟩ := Tree.scale (by decide : 0 < 1016) ha ht
  obtain ⟨n,hn,hc⟩ := extra (by omega) hB hBp ho
  refine ⟨n,lt_of_le_of_lt ?_ hn,hc⟩
  have he : 2*1016*2^(x-46) ≤ power a := by
    unfold power
    rw [show a-34 = 11+(x-46) by omega,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  calc
    _ ≤ (B^(2*1016))^(2^(x-46)) := Nat.pow_le_pow_left hdB _
    _ = B^(2*1016*2^(x-46)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he

theorem start_eq (x : ℕ) : Rate.start 6 0 x = start x := by
  simp only [start, Rate.start, Rate.index, mul_zero, pow_zero, mul_one]

lemma bound_degree {a v d : ℕ} (hv : 1 ≤ v) (ha : a ≤ v) (hd : start v ≤ d) :
    ∃ x ≥ v, start x ≤ d ∧ (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) / (2:ℝ)^(7+a)) ≤
       (d:ℝ)^(2^(x-a):ℕ) := by
  rw [←start_eq] at hd
  obtain ⟨x,hx,lo,hi⟩ := Rate.at_degree (by decide : 1 ≤ 6) hv ha hd
  rw [start_eq] at lo
  exact ⟨x,hx,lo,by simpa only [Rate.gamma,pow_zero,div_one,add_zero] using hi⟩

end Thirteen.Clique

namespace Thirteen.Robust

/-- Degree and number of cycles, with an integer threshold. -/
theorem grid_bound (x : ℕ) (hx : 40 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+6))) ≤ d) :
    ∃ N : ℕ, d^(2^(x-34)) < N ∧ ManyCycles d N :=
  Clique.planar_use hx hd

/-- The partition argument gives a square root of the second logarithm. -/
theorem grid_growth :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) / (2:ℝ)^41) < (N:ℝ) ∧ ManyCycles d N := by
  have hv : 1 ≤ 40 := by decide
  have hd₀ : 1 ≤ Clique.start 40 := by
    rw [←Clique.start_eq]
    exact hv.trans (Rate.above _ _ hv).le
  refine ⟨Clique.start 40,hd₀,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Clique.bound_degree hv (by decide : 34 ≤ 40) hd
  obtain ⟨N,hN,hM⟩ := grid_bound x hx d hl
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

#print axioms grid_growth

end Thirteen.Robust

namespace Thirteen.Classic

/-- Degree and number of cycles, with an integer threshold. -/
theorem grid_bound (x : ℕ) (hx : 40 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+6))) ≤ d) :
    ∃ N : ℕ, d^(2^(x-34)) < N ∧ ManyInteger d N :=
  Clique.classical_use hx hd

/-- The partition argument gives a square root of the second logarithm. -/
theorem grid_growth :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) / (2:ℝ)^41) < (N:ℝ) ∧ ManyInteger d N := by
  have hv : 1 ≤ 40 := by decide
  have hd₀ : 1 ≤ Clique.start 40 := by
    rw [←Clique.start_eq]
    exact hv.trans (Rate.above _ _ hv).le
  refine ⟨Clique.start 40,hd₀,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Clique.bound_degree hv (by decide : 34 ≤ 40) hd
  obtain ⟨N,hN,hM⟩ := grid_bound x hx d hl
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

#print axioms grid_growth

end Thirteen.Classic

namespace Thirteen.Classic.OneEven

/-- Degree and number of cycles, with an integer threshold. -/
theorem grid_bound (x : ℕ) (hx : 46 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+6))) ≤ d) (ho : Odd d) :
    ∃ N : ℕ, d^(2^(x-46)) < N ∧ Count d N :=
  Clique.restricted hx hd ho

/-- The partition argument gives a square root of the second logarithm. -/
theorem grid_growth :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Odd d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) / (2:ℝ)^53) < (N:ℝ) ∧ Count d N := by
  have hv : 1 ≤ 46 := by decide
  have hd₀ : 1 ≤ Clique.start 46 := by
    rw [←Clique.start_eq]
    exact hv.trans (Rate.above _ _ hv).le
  refine ⟨Clique.start 46,hd₀,?_⟩
  intro d hd ho
  obtain ⟨x,hx,hl,hu⟩ := Clique.bound_degree hv (by decide : 46 ≤ 46) hd
  obtain ⟨N,hN,hM⟩ := grid_bound x hx d hl ho
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

#print axioms grid_growth

end Thirteen.Classic.OneEven
