module

public import Thirteen.OneEven.IntegerStatement
public import Thirteen.OneEven.Board
public import Thirteen.OneEven.Rational
public import Thirteen.Integral.Main

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Polynomial

theorem paired_count {F : Polynomial ℝ} {μ : ℝ} {D R : ℕ}
    (hd : F.natDegree < D) (h₁ : F.coeff 1 = 0) (hn : 3 < D) (ho : Odd D) (hμ : 0 < μ)
    (hF : ∀ x, F.eval x + F.eval (-x) = 2*F.eval 0+x^2)
    (hp : Paired (reflected F) μ R) : Count D R := by
  obtain ⟨a,b,x,h⟩ := paired_signals hμ zero_lt_one hp
  let f := normalized (reflected F) μ 1
  have hf : f = C (Real.sqrt μ)⁻¹ * (F-C (F.eval 0)) := by
    apply Polynomial.funext
    intro t
    simp [f,normalized_eval]
    ring
  have he : QuadraticEven f := by
    apply quadratic_of_eval (a := (Real.sqrt μ)⁻¹) (by positivity)
    intro t
    rw [hf]
    simp only [eval_mul,eval_C,eval_sub]
    linear_combination (Real.sqrt μ)⁻¹ * hF t
  have hf₁ : f.coeff 1 = 0 := by simp [hf,h₁]
  have hfD : f.natDegree < D := by
    rw [hf]
    have ha := natDegree_mul_le (p := C (Real.sqrt μ)⁻¹) (q := F-C (F.eval 0))
    have hb := natDegree_sub_le F (C (F.eval 0))
    rw [natDegree_C] at ha hb
    omega
  obtain ⟨g,gm,gd,g0,g1,gz,gh,hC⟩ :=
    h.integer (normalized_zero _ _ _) hf₁ hn hfD
  change ∀ j, j ≠ 3 → j ≠ D → ∃ w : ℝ, 0 < w ∧ g.coeff j = w*f.coeff j at gh
  refine ⟨g,gm,gd,g0,g1,?_,gz,hC⟩
  constructor
  · obtain ⟨w,hw,heq⟩ := gh 2 (by decide) (by omega)
    rw [heq]
    exact mul_pos hw he.1
  · intro j hj hj'
    obtain ⟨w,hw,hc⟩ := gh j (by obtain ⟨_,h⟩ := hj; omega) (by
      obtain ⟨_,h⟩ := hj
      obtain ⟨_,h'⟩ := ho
      omega)
    rw [hc,he.2 _ hj hj',mul_zero]

theorem Board.count {D m R : ℕ} {u v : List Letter} {X A B : Fin (R+1) → ℝ}
    (F : Board D m u v) (hd : 3 < D) (hD : Odd D) (hR : 0 < R)
    (hx : StrictMono X) (hp : 0 < X 0)
    (hu : ∀ i, Passes u (X i) (A i)) (hv : ∀ i, Passes v (X i) (B i))
    (hs : Alternates (fun i => A i-B i)) : Count D R := by
  obtain ⟨G,μ,hμ,hg,hg₁,hG,he⟩ := F.pair hR hx hp hu hv hs
  exact paired_count hg hg₁ hd hD hμ hG he

end Thirteen.Classic.OneEven
