module

public import Thirteen.Tau.Main
public import Thirteen.Sums.Threshold
public import Thirteen.Sums.Rate

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators

/-- A budget and a lower bound for distinct positive real roots. -/
def IntegralExample (d n : ℕ) : Prop :=
  ∃ k m t : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧ k*m*t ≤ d ∧
    ∃ P : Fin k → Fin m → Polynomial ℤ, (∀ i j, (P i j).support.card ≤ t) ∧
      let f := (∑ i, ∏ j, P i j).map (Int.castRingHom ℝ)
      f ≠ 0 ∧ n ≤ (f.roots.toFinset.filter (fun x => 0 < x)).card

/-- A single layer of sums of products, without recursive interpolation. -/
theorem explicit_bound (x : ℕ) (hx : 15 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+15)*x^2)) ≤ d) :
    ∃ N : ℕ, d^(2^(x-15)) < N ∧ IntegralExample d N := by
  obtain ⟨k,m,t,R,hk,hm,ht,hsize,hr,c,b,ha⟩ := Alphabet.planar_budget hx hd
  have hpow : m ≤ 8^m := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 8) m)
  have hs : k*m*t ≤ d := by
    apply le_trans _ hsize
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left k hpow)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hy : StrictMono (fun i : Fin (R+1) => (i.val : ℝ)) := by
    intro i j h
    exact Nat.cast_lt.mpr h
  obtain ⟨P,hP,y,hy',hpos,hsg⟩ := polynomial_samples c b _ hy ha
  obtain ⟨hn,hnr⟩ := count_roots (by omega) _ y hy' hpos hsg
  exact ⟨R,hr,k,m,t,hk,hm,ht,hs,P,hP,hn,hnr⟩



/-- All logarithms are natural. -/
theorem growth_rate :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d)) /
        Real.log (Real.log (Real.log d)) / (2:ℝ)^32) < (N:ℝ) ∧ IntegralExample d N := by
  have hb : 1 ≤ 15 := by decide
  refine ⟨Rate.start 15 1 15,hb.trans (Rate.above 15 1 hb).le,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Rate.at_degree hb hb le_rfl hd
  obtain ⟨N,hN,hM⟩ := explicit_bound x hx d hl
  simp only [Rate.gamma,pow_one] at hu
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

end Thirteen.Tau
