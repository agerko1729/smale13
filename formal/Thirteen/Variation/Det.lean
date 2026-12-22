module

public import Thirteen.Variation.Mixed
public import Thirteen.Tuning.Chord

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Variation
open Set Filter Topology

/-- Positivity of the final vertical variation on the lower ray.
The horizontal velocity is v. The scalar k comes from the derivative
of the Liénard primitive. A drift contributes −c g(x) to the variation. -/
theorem determinant {x v u y k g : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (h₀ : x 0 = 0) (h₁ : x T = 0)
    (hv₀ : v 0 < 0) (hv₁ : v T < 0) (hc : 0 ≤ c) (hy₀ : 0 ≤ y 0)
    (hpos : 0 < c ∨ 0 < y 0) (hg : ∀ r, r ≠ 0 → 0 < r*g r)
    (hk : ContinuousOn k (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-x t - k t*v t) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (y t - k t*u t-c*g (x t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (-u t) t) :
    0 < y T := by
  obtain ⟨K,_,_,hdK⟩ := Tuning.primitive hT.le hk
  let W := fun t => -Real.exp (K t)*(v t*y t + x t*u t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt W (Real.exp (K t)*c*(x t*g (x t))) t := by
    refine (((hdK t ht).exp.neg).mul (((hv t ht).mul (hy t ht)).add
      ((hx t ht).mul (hu t ht)))).congr_deriv ?_
    simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply]
    ring
  have hm : MonotoneOn W (Icc 0 T) := by
    intro a ha b hb hab
    apply Tuning.rise hab (fun t ht => (hd t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩).continuousAt.continuousWithinAt)
    intro t ht
    refine ⟨_,hd t ⟨ha.1.trans ht.1.le,ht.2.le.trans hb.2⟩,?_⟩
    by_cases h : x t = 0
    · simp [h]
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hc) (hg _ h).le
  have hh₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hh₁ : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have hp₀ : 0 < -Real.exp (K 0)*v 0 := mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _)) hv₀
  have hp₁ : 0 < -Real.exp (K T)*v T := mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _)) hv₁
  have he₀ : W 0 = (-Real.exp (K 0)*v 0)*y 0 := by simp [W,h₀,mul_assoc]
  have he₁ : W T = (-Real.exp (K T)*v T)*y T := by simp [W,h₁,mul_assoc]
  have he : 0 < W T := by
    rcases hpos with hc' | hy₀'
    · by_contra! he
      have hW : ∀ t ∈ Icc 0 T, W t = 0 := by
        intro t ht
        have h₁' := hm hh₀ ht ht.1
        have h₂' := hm ht hh₁ ht.2
        rw [he₀] at h₁'
        linarith [mul_nonneg hp₀.le hy₀]
      obtain ⟨t,ht,hn⟩ := nonzero_inside (hx 0 hh₀) hv₀.ne hT
      have hzero : W =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
        (show ∀ᶠ z in 𝓝 t, z ∈ Icc 0 T from Icc_mem_nhds ht.1 ht.2).mono hW
      have hle := hzero.deriv_eq
      rw [(hd t ⟨ht.1.le,ht.2.le⟩).deriv,deriv_const] at hle
      exact (mul_pos (mul_pos (Real.exp_pos _) hc') (hg _ hn)).ne' hle
    · apply lt_of_lt_of_le _ (hm hh₀ hh₁ hT.le)
      rw [he₀]
      exact mul_pos hp₀ hy₀'
  rw [he₁] at he
  exact pos_of_mul_pos_right he hp₁.le

end Thirteen.Classic.Variation
