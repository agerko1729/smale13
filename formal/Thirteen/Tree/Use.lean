module

public import Thirteen.Tree.Budget
public import Thirteen.Sums.Bounds

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

theorem planar_use {x d : ℕ} (hx : 16 ≤ x) (hd : start x ≤ d) (hn : Network x) :
    ∃ N : ℕ, d^(power x) < N ∧ Robust.ManyCycles d N := by
  obtain ⟨L,R,hs,hr,f,hf,hAlt⟩ := planar_budget hx hd hn
  let X : Fin (R+1) → ℝ := fun i => i.val
  have hm : StrictMono X := fun _ _ h => Nat.cast_lt.mpr h
  obtain ⟨w,hw,Y,hY,hsg⟩ := hf.realize X
  have ha := Word.tube_alternates hAlt hsg
  have hp : 0 < w.length := by
    cases w with
    | cons _ _ => simp
    | nil =>
      let i : Fin R := ⟨0,by omega⟩
      have he : X i.castSucc = Y i.castSucc := hY _
      have h : (Y i.castSucc-X i.castSucc)*(Y i.succ-X i.succ) < 0 := ha i
      rw [he,sub_self,zero_mul] at h
      exact (lt_irrefl _ h).elim
  obtain ⟨F,hF⟩ := realize_pulses w hp X Y hm hY ha
  exact ⟨R,hr,Robust.traces_many F hm hF (by omega)⟩

open Classic in
theorem classical_use {x d : ℕ} (hx : 16 ≤ x) (hd : start x ≤ d) (hn : Network x) :
    ∃ N : ℕ, d^(power x) < N ∧ Classic.ManyInteger d N := by
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := classical_budget hx hd hn
  obtain ⟨a,ha,hlo,ho,hhi⟩ := odd_room hcost
  obtain ⟨U,V,hU,hV,hUd,hVd,A,B,hA,hB,halt⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  obtain ⟨F,μ,hμ,hdeg,hcoeff,hflat,hp⟩ := realize_flat_words ho ha U V hU hV hUd hVd
    Z A B hz (Real.exp_pos _) hA hB halt
  exact ⟨R,hR,paired_integer hdeg hcoeff hlo ho hμ hflat hp hhi⟩

end Thirteen.Tree
