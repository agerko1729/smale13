module

public import Thirteen.Assign.Network
public import Thirteen.Tree.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Assign
open Clique
open Sums (radix)

theorem size_bound {h K : ℕ} (hh : 4 ≤ h) (hk : 1 ≤ K) (hu : K^8 ≤ 2^h) :
    3*K^5 ≤ radix h := by
  by_cases h₁ : K = 1
  · have hs := Nat.lt_two_pow_self (n := h+1)
    simp only [h₁,one_pow,mul_one,radix]
    omega
  · have hs : 3 ≤ K^3 := by
      have ht := Nat.pow_le_pow_left (by omega : 2 ≤ K) 3
      omega
    calc
      _ ≤ K^3*K^5 := Nat.mul_le_mul_right _ hs
      _ = K^8 := (pow_add K 3 5).symm
      _ ≤ 2^h := hu
      _ ≤ radix h := Nat.pow_le_pow_right (by decide) (by omega)

theorem graph_energy {h K : ℕ} (hh : 4 ≤ h) (hk : 1 ≤ K) (hu : K^8 ≤ 2^h) :
    let n := Graph.budget (radix h)
    Clique.energy (weights n K)*K^2 ≤ 4096*n*n := by
  have h₁ := size_bound hh hk hu
  have h₂ : K^2 ≤ K^5 := Nat.pow_le_pow_right hk (by decide)
  have h₃ : 2 ≤ radix h := by have := Nat.one_le_pow 5 K hk; omega
  obtain ⟨ha,hb,_⟩ := Graph.budget_range h₃
  exact energy (by omega)

/-- The Gaussian bit network as a sum over matching integer partitions. -/
theorem graph {h K : ℕ} (hh : 4 ≤ h) (hk : 1 ≤ K) (hu : K^8 ≤ 2^h) :
    let r := radix h
    let n := Graph.budget r
    let Z := Tree.grid (2*Graph.temperature r) (2^(2*n))
    ∃ T : Tables (weights n K),
      value (weights n K) T = weighted (Graph.Wire r) (Fin r) Graph.table Graph.coeff Graph.rate ∧
      ∀ i v, Recurse.Computed Z 0 (2^(32*n/K+1)) (T i v) := by
  have h₁ := size_bound hh hk hu
  have h₂ : 2 ≤ radix h := by have := Nat.one_le_pow 5 K hk; omega
  obtain ⟨ha,hb,_⟩ := Graph.budget_range h₂
  exact network Graph.table Graph.coeff Graph.rate hk (h₁.trans (ha.trans hb))
    _ (Graph.sparse h₁) (Sums.mesh_slope _ (by omega))

#print axioms graph

end Thirteen.Assign
