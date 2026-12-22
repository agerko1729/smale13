module

public import Thirteen.Integral.Statement
public import Thirteen.Integral.Cubic
public import Thirteen.Integral.Round
public import Thirteen.Integral.Dilation
public import Thirteen.Integral.Denominators
public import Thirteen.Variation.Cubic

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- A cubic tilt gives nondegenerate returns. Rational rounding with
fixed signs, a small new leading coefficient and a positive dilation
give an exact-degree monic primitive with integer coefficients. -/
theorem Signals.integer {f : Polynomial ℝ} {D R : ℕ} {a b : ℝ} {x : Fin (R+1) → ℝ}
    (h : Signals f a b x) (h0 : f.eval 0 = 0) (h1 : f.coeff 1 = 0)
    (h3 : 3 < D) (hd : f.natDegree < D) :
    ∃ g : Polynomial ℝ, g.Monic ∧ g.natDegree = D ∧ g.eval 0 = 0 ∧ g.coeff 1 = 0 ∧
      (∀ j, ∃ n : ℤ, g.coeff j = n) ∧
      (∀ j, j ≠ 3 → j ≠ D → ∃ w : ℝ, 0 < w ∧ g.coeff j = w*f.coeff j) ∧
      ∃ C : Fin R → Set Point, Function.Injective C ∧ (∀ i, HyperbolicCycle g (C i)) ∧ Nested C := by
  obtain ⟨p,_,hp⟩ := h.choose_cubic (cubic_slopes h0)
  obtain ⟨u,hu,hs,hq,hr⟩ := hp.round (tiltAt_lt hd h3 p)
  have hsign {j : ℕ} (hj : j ≠ 3) : ∃ w : ℝ, 0 < w ∧ u.coeff j = w*f.coeff j := by
    simpa only [tiltAt_coeff,ite_eq_right hj,add_zero] using hs j
  have hu0 : u.eval 0 = 0 := by
    obtain ⟨w,_,hw⟩ := hsign (by decide : 0 ≠ 3)
    simpa only [Polynomial.coeff_zero_eq_eval_zero,h0,mul_zero] using hw
  have hu1 : u.coeff 1 = 0 := by
    obtain ⟨w,_,hw⟩ := hsign (by decide : 1 ≠ 3)
    simpa only [h1,mul_zero] using hw
  obtain ⟨n,hn,hz,he⟩ := common_denominator hq (by omega : 1 < D) (hr.nearby D)
  let v := (n:ℝ)⁻¹
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨hm,hg,hg0⟩ := raised_data hu hu0 hv
  have hg1 : (raised u v D).coeff 1 = 0 := by
    rw [raised_coeff (by omega : 1 ≠ D),hu1,mul_zero]
  have HH := he.dilate hv (raised_eval u (by omega : 0 < D) hv)
  refine ⟨_,hm,hg,hg0,hg1,raised_integer hn hu hu0 hu1 hz,?_,HH.cycles hg0⟩
  intro j hj hj'
  obtain ⟨w,hw,hw'⟩ := hsign hj
  exact ⟨v*(v⁻¹)^j*w,by positivity,by simp only [raised_coeff hj',hw',mul_assoc]⟩

theorem paired_integer {F : Polynomial ℝ} {μ : ℝ} {d R D : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 3 < d) (ho : Odd d) (hμ : 0 < μ)
    (hflat : F.coeff 1 = 0) (hp : Paired F μ R) (hle : d < D) : ManyInteger D R := by
  obtain ⟨w,hw,_,he⟩ := normalize hd hl (by omega) ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  obtain ⟨g,gm,gd,g0,g1,gq,_,hC⟩ :=
    h.integer (normalized_zero F μ w) (normalized_flat hflat μ w) (hn.trans hle) (he.trans_lt hle)
  exact ⟨g,gm,gd,g0,g1,gq,hC⟩

#print axioms paired_integer

end Thirteen.Classic
