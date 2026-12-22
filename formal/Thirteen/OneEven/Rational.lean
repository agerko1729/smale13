module

public import Thirteen.Nest.Rational
public import Thirteen.OneEven.Statement
public import Thirteen.Nest.Nearby
public import Thirteen.Nest.Hyperbolic

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- Rationalize coefficients one at a time. At each step the return data
persist on the entire compact ordinate interval. -/
theorem rational {f : Polynomial ℝ} {d R : ℕ} {a b : ℝ}
    {x : Fin (R+1) → ℝ} (h : RegularSignals f a b x) (hm : f.Monic)
    (hd : f.natDegree = d) (hf : f.eval 0 = 0) (he : QuadraticEven f) : Many d R := by
  have aux (n : ℕ) (hn : n ≤ d) :
      ∃ g : Polynomial ℝ, g.Monic ∧ g.natDegree = d ∧ g.eval 0 = 0 ∧ QuadraticEven g ∧
        (∀ j < n, ∃ r : ℚ, g.coeff j = r) ∧ RegularSignals g a b x := by
    induction n with
    | zero => exact ⟨f,hm,hd,hf,he,fun _ hj => (Nat.not_lt_zero _ hj).elim,h⟩
    | succ n ih =>
      obtain ⟨g,hgm,hgd,hg0,hge,hgq,hgr⟩ := ih (le_trans (Nat.le_succ n) hn)
      by_cases he : Even n ∧ n ≠ 2
      · refine ⟨g,hgm,hgd,hg0,hge,fun j hj => ?_,hgr⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
        · exact ⟨0,by simpa using hge.2 _ he.1 he.2⟩
        · exact hgq j hlt
      · have hn' : 0 < n := by
          by_contra hh
          have : n = 0 := by omega
          simp [this] at he
        obtain ⟨l,u,hu,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hgr.nearby n)
        obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right (g.coeff n) hu.2)
        let p := (r:ℝ) - g.coeff n
        have hp : p ∈ Ioo l u := by
          unfold p
          constructor <;> linarith [hu.1]
        have hp' : 0 < p := sub_pos.mpr hr
        obtain ⟨hm',hd',hf'⟩ := tiltAt_data hgm hgd hg0 hn' (Nat.lt_of_succ_le hn) p
        have he' : QuadraticEven (tiltAt g n p) := by
          constructor
          · rw [tiltAt_coeff]
            split_ifs <;> linarith [hge.1]
          · intro j hj hj'
            have hne : j ≠ n := fun e => he (e ▸ And.intro hj hj')
            simp [tiltAt_coeff,hne,hge.2 j hj hj']
        refine ⟨_,hm',hd',hf',he',fun j hj => ?_,hh hp⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
        · refine ⟨r,?_⟩
          rw [tiltAt_coeff,ite_eq_left rfl]
          unfold p
          ring
        · rw [tiltAt_coeff,ite_eq_right hlt.ne,add_zero]
          exact hgq j hlt
  obtain ⟨g,gm,gd,g0,ge,gq,gr⟩ := aux d le_rfl
  refine ⟨g,gm,gd,g0,ge,fun j => ?_,gr.cycles g0⟩
  rcases lt_trichotomy j d with hlt | he | hgt
  · exact gq j hlt
  · refine ⟨1,?_⟩
    rw [he,← gd,Rat.cast_one]
    exact gm
  · refine ⟨0,?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (gd.trans_lt hgt),Rat.cast_zero]

open Polynomial

theorem comp_neg (F : Polynomial ℝ) (j : ℕ) :
    (F.comp (-X)).coeff j = (-1)^j*F.coeff j := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
    rw [show (-X : Polynomial ℝ) = C (-1)*X by simp,mul_pow,←map_pow]
    simp only [coeff_C_mul,coeff_X_pow]
    by_cases h : j = i <;> simp [h,mul_comm]

theorem quadratic_of_eval {f : Polynomial ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ x, f.eval x + f.eval (-x) = a*x^2) : QuadraticEven f := by
  have he : f + f.comp (-X) = C a * X^2 := by
    apply Polynomial.funext
    simpa using h
  have ht (j : ℕ) (hj : Even j) :
      2*f.coeff j = a*(if j = 2 then 1 else 0) := by
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff j) he
    simpa [coeff_X_pow,comp_neg,hj.neg_one_pow,two_mul] using hh
  refine ⟨?_,?_⟩
  · have hh := ht 2 (by decide)
    simp only [↓reduceIte,mul_one] at hh
    linarith
  · intro j hj he'
    simpa [he'] using ht j hj

theorem paired_many {F : Polynomial ℝ} {μ : ℝ} {d R : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hF : ∀ x, F.eval x + F.eval (-x) = 2 * F.eval 0 - x^2)
    (hp : Paired F μ R) : Many d R := by
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  have hf := normalized_zero F μ w
  obtain ⟨p,_,hr⟩ := h.choose_regular (return_slopes hf)
  obtain ⟨hm',hd',hf'⟩ := shifted_data hm he hf hn p
  refine rational hr hm' hd' hf' (quadratic_of_eval (a := w/Real.sqrt μ) (by positivity) ?_)
  intro u
  simp only [shifted,eval_add,eval_mul,eval_C,eval_X,normalized_eval,neg_mul]
  have hh := hF (w*u)
  have hs := Real.sqrt_pos.mpr hμ
  field_simp
  linarith

end Thirteen.Classic.OneEven
