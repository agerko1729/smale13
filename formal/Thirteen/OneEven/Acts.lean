module

public import Thirteen.OneEven.Core
public import Thirteen.OneEven.Tail

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning

theorem passes_le {w : List Letter} {x z : ℝ} (h : Passes w x z) : x ≤ z := by
  induction w generalizing x with
  | nil => exact le_of_eq h
  | cons g w ih =>
    obtain ⟨y,h,h'⟩ := h
    exact (Wells.pass_nondec h).trans (ih h')

theorem performs {m n : ℕ} (K : Wells.Board m n) (s : Bool) (w : List Letter)
    (hw : w.length ≤ n) (he : ∀ i : Fin (n+1), K.entry (s,i) = w[i.val]?) :
    Acts (family K s) m w := by
  let f := family K s
  have ha : 0 < foot s := by cases s <;> norm_num [foot]
  have hb : foot s + 1/8 < 1 := by cases s <;> norm_num [foot]
  have hcell (i : Fin (n+1)) : 0 ≤ gate s n (i.val+1) ∧ gate s n i.val < 1 := by
    unfold gate
    constructor <;> linarith [(Wells.cell_bounds i).1,(Wells.cell_bounds i).2]
  intro y hy q l x z hq hlim hx hp
  have hl : ∀ᶠ i in atTop, 0 < l i := hlim.eventually (lt_mem_nhds hx)
  let P := fun j v => Tendsto (fun i => f.hi m 1 (q i) (l i) (gate s n j) / rho m (q i).1) atTop (𝓝 v)
  have h0 : P 0 x := by
    unfold P
    rw [gate,Wells.gate_zero]
    apply initial (by linarith) hb (formula_one K s)
      ((plate m n).crest s hy (family_zero K s y)).slope _ hq hx hlim
    intro t ht
    exact neg K s hy ⟨by linarith [ht.1],ht.2⟩ (Or.inr ht.1)
  have h : P (n+1) z := by
    apply Wells.walk (Nat.le_succ_of_le hw) hx hp h0
    · intro j hj g hg u v hu huv hi
      let i : Fin (n+1) := ⟨j,hj⟩
      have hgi := (he i).trans hg
      exact active (hcell i).1 (center_inner (s,i)) (hcell i).2
        hq hl hu huv hi (core_est K (s,i) g hgi hq) (tail_some K (s,i) hy hq hgi)
    · intro j hj hg u hu hi
      let i : Fin (n+1) := ⟨j,hj⟩
      have hgi := (he i).trans hg
      exact inactive (hcell i).1 ((center_inner (s,i)).1.trans (center_inner (s,i)).2)
        (hcell i).2 hq hl hu hi (tail_none K (s,i) hy hq hgi)
  have hf : Tendsto (fun i => f.hi m 1 (q i) (l i) (foot s) / rho m (q i).1) atTop (𝓝 z) := by
    simpa only [P,gate,Wells.gate_end,add_zero] using h
  exact inactive le_rfl ha (by linarith) hq hl (hx.trans_le (passes_le hp)) hf (side_tail K s hy hq)

end Thirteen.Classic.OneEven
