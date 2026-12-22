module

public import Thirteen.Lie.Integral

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Word Filter Topology Classic Sums
namespace Stage

/-- Algebraic identities that produce a regular passage through a compactified well. -/
def Codes (w : ℝ → List Letter) (A B C : E) (p q : ℝ) : Prop :=
  ∀ (t x y : ℝ) (d : E), 0 < t → (∀ v : I, 0 < d v) →
    (∀ v : I, d v *
      (1 + (y / Real.exp x - 1 + t * mode p x * prim (A*d) v) * B v +
        t * mode q x * C v) = 1) →
    Passes (w t) y (y + Real.exp x * t * mode p x * outlet A d)

theorem positive_limit {d : ℝ → E} (hd : Tendsto d right (𝓝 1)) :
    ∀ᶠ t in right, ∀ v : I, 0 < d t v := by
  have h := (hd.sub_const 1).norm
  simp only [sub_self,norm_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht v
  have hh := (ContinuousMap.norm_coe_le_norm (d t - 1) v).trans_lt ht
  change |d t v - 1| < 1 at hh
  linarith [(abs_lt.mp hh).1]

variable {w : ℝ → List Letter} {A B C : E} {p q : ℝ} {Q L n : ℕ}

theorem Codes.run (code : Codes w A B C p q) (hfit : ∀ t, Fits Q L (w t)) :
    Run Q L n (model (operator A B) p q n C (outlet A)) := by
  refine ⟨w,hfit,?_⟩
  intro t x y x₀ ht hx hy
  obtain ⟨e,he,ee⟩ := hy
  have ht₀ := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto (fun s => Real.exp (x s)) right (𝓝 (Real.exp x₀)) :=
    (Real.continuous_exp.tendsto _).comp hx
  have hp (p : ℝ) : Tendsto (fun s => mode p (x s)) right (𝓝 (mode p x₀)) :=
    (Real.continuous_exp.tendsto _).comp (hx.const_mul p)
  let a := fun s => mode p (x s) • (1:E)
  let b := fun s => mode q (x s) • C
  let c := fun s => (e s / Real.exp (x s)) • B
  have hc : Tendsto c right (𝓝 0) := by
    simpa [c] using (he.div hu (Real.exp_ne_zero x₀)).smul_const B
  let D := operator A B
  let J := outlet A
  obtain ⟨d,k,hd,hk,ek⟩ := Equation.match_solution D (a := a) (b := b)
    ht₀ ((hp p).smul_const 1) ((hp q).smul_const C) hc n
  refine ⟨fun s => y s + Real.exp (x s)*t s*mode p (x s)*J (d s),?_,?_⟩
  · filter_upwards [ht.eventually self_mem_nhdsWithin,positive_limit hd,ee,ek]
      with s h₁ h₂ h₃ h₄
    apply code (t s) (x s) (y s) (d s) h₁ h₂
    intro v
    have hh := congrArg (fun u : E => u v) h₄.1
    simp only [a,b,c,D,ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,
      op_apply, mul_one] at hh
    rw [h₃,add_div,div_self (Real.exp_ne_zero _),mul_div_assoc]
    linear_combination hh
  · let e' := fun s => e s + Real.exp (x s)*t s*mode p (x s)*J (k s)
    have hJ := (J.continuous.tendsto _).comp hk
    have he' : Tendsto e' right (𝓝 0) := by
      simpa [e',Function.comp_def] using he.add (((hu.mul ht₀).mul (hp p)).mul hJ)
    refine ⟨e',he',?_⟩
    have hm := (ht₀.prodMk_nhds hx).eventually (model_value D p q n C J x₀)
    filter_upwards [hm,ek,ee] with s h₁ h₂ h₃
    change _ = Real.exp ((model D p q n C J).go _ _) + _
    rw [h₁,h₂.2,map_add,map_smul,h₃]
    simp only [e',dr,trial,a,b,smul_eq_mul]
    ring

end Stage

end
end Thirteen.Lie
