module

public import Thirteen.Nest.RationalStatement
public import Thirteen.Nest.Nearby
public import Thirteen.Nest.Hyperbolic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- Rationalize coefficients one at a time. At each step the return data
persist on the entire compact ordinate interval. -/
theorem RegularSignals.rational {f : Polynomial ℝ} {d R : ℕ} {a b : ℝ}
    {x : Fin (R+1) → ℝ} (h : RegularSignals f a b x) (hm : f.Monic)
    (hd : f.natDegree = d) (hf : f.eval 0 = 0) : ManyRational d R := by
  have aux (n : ℕ) (hn : n ≤ d) :
      ∃ g : Polynomial ℝ, g.Monic ∧ g.natDegree = d ∧ g.eval 0 = 0 ∧
        (∀ j < n, ∃ r : ℚ, g.coeff j = r) ∧ RegularSignals g a b x := by
    induction n with
    | zero => exact ⟨f,hm,hd,hf,fun _ hj => (Nat.not_lt_zero _ hj).elim,h⟩
    | succ n ih =>
      obtain ⟨g,hgm,hgd,hg0,hgq,hgr⟩ := ih (le_trans (Nat.le_succ n) hn)
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · refine ⟨g,hgm,hgd,hg0,fun j hj => ?_,hgr⟩
        have he : j = 0 := by omega
        refine ⟨0,?_⟩
        simp [he,Polynomial.coeff_zero_eq_eval_zero,hg0]
      · obtain ⟨l,u,hu,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hgr.nearby n)
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (add_lt_add_right (hu.1.trans hu.2) (g.coeff n))
        let p := (r:ℝ) - g.coeff n
        have hp : p ∈ Ioo l u := by
          unfold p
          constructor <;> linarith
        obtain ⟨hm',hd',hf'⟩ := tiltAt_data hgm hgd hg0 hn' (Nat.lt_of_succ_le hn) p
        refine ⟨_,hm',hd',hf',fun j hj => ?_,hh hp⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
        · refine ⟨r,?_⟩
          rw [tiltAt_coeff,ite_eq_left rfl]
          unfold p
          ring
        · rw [tiltAt_coeff,ite_eq_right hlt.ne,add_zero]
          exact hgq j hlt
  obtain ⟨g,gm,gd,g0,gq,gr⟩ := aux d le_rfl
  refine ⟨g,gm,gd,g0,fun j => ?_,gr.cycles g0⟩
  rcases lt_trichotomy j d with hlt | he | hgt
  · exact gq j hlt
  · refine ⟨1,?_⟩
    rw [he,← gd,Rat.cast_one]
    exact gm
  · refine ⟨0,?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (gd.trans_lt hgt),Rat.cast_zero]

theorem paired_rational {F : Polynomial ℝ} {μ : ℝ} {d R : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hp : Paired F μ R) : ManyRational d R := by
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  have hf := normalized_zero F μ w
  obtain ⟨p,_,hr⟩ := h.choose_regular (return_slopes hf)
  obtain ⟨hm',hd',hf'⟩ := shifted_data hm he hf hn p
  exact hr.rational hm' hd' hf'

#print axioms paired_rational

end Thirteen.Classic
