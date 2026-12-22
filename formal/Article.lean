module
public import ArticleStatement
public import Thirteen.Estimate

/-! The proof of the complete, stand-alone statement of Theorem 1.1. -/

@[expose] public section
noncomputable section
namespace Smale13.Article

open Thirteen

/-- Theorem 1.1 of the manuscript, including the assertion proved in Appendix A. -/
theorem main : Statement := by
  refine ⟨((2 : ℝ)^53)⁻¹, by positivity, max 1 (threshold 46), le_max_left .., ?_⟩
  intro d hd
  have h1 : 1 ≤ d := (le_max_left ..).trans hd
  have ht : threshold 46 ≤ d := (le_max_right ..).trans hd
  obtain ⟨x, hx, hl, hu⟩ :=
    Clique.bound_degree (by decide : 1 ≤ 46) (by decide : 46 ≤ 46) ht
  have h40 : 40 ≤ x := le_trans (by decide : 40 ≤ 46) hx
  have hsmall : d ^ (2 ^ (x - 46)) ≤ d ^ (2 ^ (x - 34)) :=
    Nat.pow_le_pow_right h1 (Nat.pow_le_pow_right (by decide) (by omega))
  let b := (d : ℝ) ^ (((2 : ℝ)^53)⁻¹ * Real.sqrt (Real.log (Real.log d)))
  have bound {N : ℕ} (hN : d ^ (2 ^ (x - 46)) < N) : b < N := by
    have hh : rate d 53 < (N : ℝ) := hu.trans_lt (by exact_mod_cast hN)
    simpa only [b, rate, div_eq_mul_inv, mul_comm] using hh
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN, V, hV, C, hi, hc, hn⟩ := Robust.grid_bound x h40 d hl
    refine ⟨V, hV, N, bound (hsmall.trans_lt hN), C, hi, ?_, hn⟩
    intro i
    exact ⟨⟨(hc i).1.1, Universal.planar_isolation (hc i)⟩, (hc i).2⟩
  · obtain ⟨N, hN, f, hm, hf, h0, hf1, hz, C, hi, hc, hn⟩ :=
      Classic.grid_bound x h40 d hl
    refine ⟨f, hm, hf, h0, hf1, hz, N, bound (hsmall.trans_lt hN), C, hi, ?_, hn⟩
    intro i
    exact ⟨⟨(hc i).1.1, Universal.lienard_isolation (hc i)⟩, (hc i).2⟩
  · intro ho
    obtain ⟨N, hN, f, hm, hf, h0, hf1, hq, hz, C, hi, hc, hn⟩ :=
      Classic.OneEven.grid_bound x hx d hl ho
    refine ⟨f, ⟨hm, hf, h0, hf1, hz, N, bound hN, C, hi, ?_, hn⟩, hq⟩
    intro i
    exact ⟨⟨(hc i).1.1, Universal.lienard_isolation (hc i)⟩, (hc i).2⟩

#print axioms main

end Smale13.Article
