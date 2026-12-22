module

public import Thirteen.Recurse.Main
public import Thirteen.Tree.Gamma
public import Thirteen.Tree.Use

@[expose] public section

noncomputable section
namespace Thirteen
open scoped BigOperators

namespace Tree
open Sums (radix mesh_slope)

theorem network {x : ℕ} (hx : 16 ≤ x) : Network x := by
  intro h hK
  have hx' : 0 < x := by omega
  obtain ⟨hα,hγ⟩ := network_range hx hK
  have hJ : 2^h ≤ radix h := Nat.pow_le_pow_right (by decide) (by omega)
  have hi := Alphabet.sparse x hJ
  let Z := grid (2*Graph.temperature (radix h)) (2^(2*Graph.budget (radix h)))
  exact Recurse.contract (by omega) hK hα hγ (Alphabet.pack (radix h) x hx')
    _ _ hi (Alphabet.local_table hx') Graph.coeff Graph.rate Z (mesh_slope _ (by unfold radix; positivity))

end Tree

namespace Robust

theorem enhanced_explicit_bound (x : ℕ) (hx : 16 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+15)*x)) ≤ d) :
    ∃ N : ℕ, d^(2^(x-16)) < N ∧ ManyCycles d N :=
  Tree.planar_use hx hd (Tree.network hx)

/-- The improvement from recursively separating the smaller groups. -/
theorem enhanced_growth_rate :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d) /
        Real.log (Real.log (Real.log d))) / (2:ℝ)^33) < (N:ℝ) ∧ ManyCycles d N := by
  have hb : 1 ≤ 16 := by decide
  refine ⟨Tree.start 16,hb.trans (Tree.above hb).le,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Tree.at_degree le_rfl hd
  obtain ⟨N,hN,hM⟩ := enhanced_explicit_bound x hx d hl
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

#print axioms enhanced_growth_rate

end Robust

namespace Classic

theorem enhanced_explicit_bound (x : ℕ) (hx : 16 ≤ x) (d : ℕ)
    (hd : 2^(2^(4^(x+15)*x)) ≤ d) :
    ∃ N : ℕ, d^(2^(x-16)) < N ∧ ManyInteger d N :=
  Tree.classical_use hx hd (Tree.network hx)

/-- The improvement from recursively separating the smaller groups. -/
theorem enhanced_growth_rate :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∃ N : ℕ,
      (d:ℝ)^(Real.sqrt (Real.log (Real.log d) /
        Real.log (Real.log (Real.log d))) / (2:ℝ)^33) < (N:ℝ) ∧ ManyInteger d N := by
  have hb : 1 ≤ 16 := by decide
  refine ⟨Tree.start 16,hb.trans (Tree.above hb).le,?_⟩
  intro d hd
  obtain ⟨x,hx,hl,hu⟩ := Tree.at_degree le_rfl hd
  obtain ⟨N,hN,hM⟩ := enhanced_explicit_bound x hx d hl
  exact ⟨N,hu.trans_lt (by exact_mod_cast hN),hM⟩

#print axioms enhanced_growth_rate

end Classic

end Thirteen
