module

public import Thirteen.Nest.Nearby

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Polynomial

def SignsOf (f g : Polynomial ℝ) := ∀ j, ∃ w : ℝ, 0 < w ∧ g.coeff j = w*f.coeff j

theorem SignsOf.zero {f g : Polynomial ℝ} (h : SignsOf f g) {j : ℕ} (hj : f.coeff j = 0) :
    g.coeff j = 0 := by
  obtain ⟨w,_,hw⟩ := h j
  rw [hw,hj,mul_zero]

theorem tiltAt_lt {f : Polynomial ℝ} {D j : ℕ} (hd : f.natDegree < D) (hj : j < D) (p : ℝ) :
    (tiltAt f j p).natDegree < D := by
  unfold tiltAt
  refine (natDegree_add_le _ _).trans_lt (max_lt hd ?_)
  apply natDegree_mul_le.trans_lt
  simpa using hj

private theorem round_one (z : ℝ) {P : ℝ → Prop} (hp : ∀ᶠ p in 𝓝 (0 : ℝ), P p) :
    ∃ p : ℝ, P p ∧ (∃ n : ℚ, z+p = n) ∧ ∃ w : ℝ, 0 < w ∧ z+p = w*z := by
  by_cases h0 : z = 0
  · exact ⟨0,hp.self_of_nhds,⟨0,by simp [h0]⟩,1,zero_lt_one,by simp⟩
  have hu : ∀ᶠ p in 𝓝 (0:ℝ), 0 < (z+p)/z := by
    have hc : ContinuousAt (fun p : ℝ => (z+p)/z) 0 := by fun_prop
    exact hc.eventually (lt_mem_nhds (by simp [h0]))
  obtain ⟨l,u,ht,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp.and hu)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (add_lt_add_right (ht.1.trans ht.2) z)
  let p := (r:ℝ)-z
  have hd : p ∈ Ioo l u := by unfold p; constructor <;> linarith
  exact ⟨p,(hh hd).1,⟨r,by dsimp [p]; ring⟩,_,(hh hd).2,(div_mul_cancel₀ _ h0).symm⟩

/-- Approximate by rational coefficients while retaining the sign of
every coefficient, all zeros, and the regular first-return data. -/
theorem RegularSignals.round {f : Polynomial ℝ} {D R : ℕ} {a b : ℝ}
    {x : Fin (R+1) → ℝ} (h : RegularSignals f a b x) (hd : f.natDegree < D) :
    ∃ g : Polynomial ℝ, g.natDegree < D ∧ SignsOf f g ∧
      (∀ j, ∃ r : ℚ, g.coeff j = r) ∧ RegularSignals g a b x := by
  have aux (n : ℕ) (hn : n ≤ D) :
      ∃ g : Polynomial ℝ, g.natDegree < D ∧ SignsOf f g ∧
        (∀ j < n, ∃ r : ℚ, g.coeff j = r) ∧ RegularSignals g a b x := by
    induction n with
    | zero =>
      exact ⟨f,hd,fun _ => ⟨1,zero_lt_one,(one_mul _).symm⟩,
        fun _ hj => (Nat.not_lt_zero _ hj).elim,h⟩
    | succ n ih =>
      obtain ⟨g,hgd,hgs,hgq,hgr⟩ := ih (le_trans (Nat.le_succ n) hn)
      obtain ⟨p,hreg,hr,w,hw,hcoeff⟩ := round_one (g.coeff n) (hgr.nearby n)
      refine ⟨_,tiltAt_lt hgd (Nat.lt_of_succ_le hn) p,?_,?_,hreg⟩
      · intro j
        obtain ⟨u,hu,he⟩ := hgs j
        rw [tiltAt_coeff]
        by_cases hj : j = n
        · subst j
          refine ⟨w*u,mul_pos hw hu,?_⟩
          rw [ite_eq_left rfl,hcoeff,he,mul_assoc]
        · exact ⟨u,hu,by rw [ite_eq_right hj,add_zero,he]⟩
      · intro j hj
        rw [tiltAt_coeff]
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
        · rwa [ite_eq_left rfl]
        · rw [ite_eq_right hlt.ne,add_zero]
          exact hgq j hlt
  obtain ⟨g,hgd,hgs,hgq,hgr⟩ := aux D le_rfl
  refine ⟨g,hgd,hgs,fun j => ?_,hgr⟩
  rcases lt_or_ge j D with hlt | hge
  · exact hgq j hlt
  · exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt (hgd.trans_le hge),Rat.cast_zero]⟩

end Thirteen.Classic
