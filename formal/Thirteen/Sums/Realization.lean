module

public import Thirteen.Sums.Threshold
public import Thirteen.Robust.Main

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open scoped BigOperators

/-- A quantitative lower bound at all sufficiently large exact degrees. -/
theorem explicit_bound (x : ℕ) (hx : 15 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+15)*x^2)) ≤ d) :
    ∃ N : ℕ, d^(2^(x-15)) < N ∧ ManyCycles d N := by
  obtain ⟨k,m,t,R,hk,hm,ht,hs,hR,c,b,ha⟩ := Alphabet.planar_budget hx hd
  exact ⟨R,hR,sps_many hk hm ht hs (by omega) c b ha⟩

end Thirteen.Robust
