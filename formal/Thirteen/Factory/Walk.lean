module

public import Thirteen.Tuning.Factory

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells

theorem pass_nondec {g : Letter} {x y : ℝ} (h : g.Pass x y) : x ≤ y := by
  obtain ⟨z,hx,hy,hd⟩ := h
  have hm : Monotone z := monotone_of_deriv_nonneg
    (fun t => (hd t).2.differentiableAt) (fun t => by
      rw [(hd t).2.deriv]
      exact (div_pos g.hc (hd t).1).le)
  have hl : x ≤ z 0 := le_of_tendsto hx ((eventually_le_atBot 0).mono (fun _ h => hm h))
  have hr : z 0 ≤ y := ge_of_tendsto hy ((eventually_ge_atTop 0).mono (fun _ h => hm h))
  exact hl.trans hr

/-- Propagate the inlet through all cells. Spare cells have the identity
as their limiting transfer. -/
theorem walk {n : ℕ} {w : List Letter} {P : ℕ → ℝ → Prop} {x z : ℝ}
    (hn : w.length ≤ n) (hx : 0 < x) (hz : Passes w x z) (hstart : P 0 x)
    (hon : ∀ i < n, ∀ g, w[i]? = some g → ∀ u v, 0 < u → g.Pass u v → P i u → P (i+1) v)
    (hoff : ∀ i < n, w[i]? = none → ∀ u, 0 < u → P i u → P (i+1) u) : P n z := by
  have hr (i : ℕ) (hi : i ≤ n) : ∃ y, 0 < y ∧ P i y ∧ Passes (w.drop i) y z := by
    induction i with
    | zero => exact ⟨x,hx,hstart,by simpa using hz⟩
    | succ i ih =>
      obtain ⟨y,hy,h,hh⟩ := ih (by omega)
      by_cases he : i < w.length
      · rw [List.drop_eq_getElem_cons he] at hh
        obtain ⟨u,hu,hv⟩ := hh
        exact ⟨u,hy.trans_le (pass_nondec hu),hon i (by omega) _ (List.getElem?_eq_getElem he)
          y u hy hu h,hv⟩
      · have h₁ : w.length ≤ i := by omega
        have h₂ : w.length ≤ i+1 := by omega
        rw [List.drop_eq_nil_of_le h₁] at hh
        rw [List.drop_eq_nil_of_le h₂]
        exact ⟨y,hy,hoff i (by omega) (List.getElem?_eq_none h₁) y hy h,hh⟩
  obtain ⟨y,_,h,he⟩ := hr n le_rfl
  rw [List.drop_eq_nil_of_le hn] at he
  exact (show y = z from he) ▸ h

end Wells

end Thirteen.Classic.Tuning
