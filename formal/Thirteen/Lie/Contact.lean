module

public import Thirteen.Lie.Profiles
public import Thirteen.Lie.Realization

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Real Sums Filter Topology Classic
namespace Stage
variable (W : Well)

/-- Exact change of variables from the integral equation to infinite time. -/
theorem codes (a : ℝ) (ha : 0 ≤ a) :
    Codes (program W a ha) (A W) (B W) (a • Cw W) (alpha W) (beta W) := by
  intro t x y d ht hd he
  let p := mode (alpha W) x
  let z := exp x
  let l := zoom W x
  have hz : 0 < z := exp_pos _
  have hl : 0 < l := zoom_pos _ _
  let f := prim (A W*d)
  let u := fun v : ℝ => y+z*t*p*f (arctan (l*v))
  let w := fun v => point (l*v)
  let U := fun v => u v + (v^W.q + t*a*v^W.k)
  have hv (v : ℝ) : d (w v) * B W (w v) * U v = z := by
    have h := he (w v)
    have e := B_point W (l*v)
    have e₁ : l^W.q = z⁻¹ := zoom_q W x
    have e₂ : mode (beta W) x * l^W.k = z⁻¹ := zoom_k W x
    rw [ContinuousMap.smul_apply,smul_eq_mul,C_point W (l*v), mul_pow] at h
    rw [mul_pow,e₁] at e
    change d (w v) * (1 + (y/z-1+t*p*f (arctan (l*v))) * B W (w v) +
      t * mode (beta W) x * (a * (B W (w v) * (l^W.k * v^W.k)))) = 1 at h
    change B W (w v) * (1+z⁻¹*v^W.q) = 1 at e
    dsimp only [U,u]
    field_simp [hz.ne'] at h e e₂
    linear_combination h + d (w v)*e - t*a*d (w v)*B W (w v)*v^W.k*e₂
  have hu (v : ℝ) : 0 < U v := by
    have h : 0 < d (w v)*B W (w v) := mul_pos (hd _) (B_pos _ _)
    exact (mul_pos_iff_of_pos_left h).mp ((hv v).symm ▸ hz)
  have der (v : ℝ) : HasDerivAt u (t/U v) v := by
    have h := ((prim_deriv (A W*d) (arctan (l*v))).comp v
      ((hasDerivAt_arctan (l*v)).comp v ((hasDerivAt_id v).const_mul l)))
    have e := (h.const_mul (z*t*p)).const_add y
    have ea : z * p * l = z⁻¹ := zoom_alpha W x
    have ew : wide (A W*d) (arctan (l*v)) = B W (w v)*(1+(l*v)^2)*d (w v) := by
      change wide (A W*d) (point (l*v)) = _
      rw [wide_here,ContinuousMap.mul_apply,A_point]
    rw [ew] at e
    apply e.congr_deriv
    have e₁ := hv v
    have e₂ := (hu v).ne'
    have e₃ : 1+(l*v)^2 ≠ 0 := by positivity
    field_simp
    rw [show z * p * B W (w v) * l * d (w v) * U v =
      (z*p*l) * (d (w v)*B W (w v)*U v) by ring, e₁, ea, inv_mul_cancel₀ hz.ne']
  have hf : Continuous f := prim_cont _
  have h₁ := tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have h₂ := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hin : Tendsto u atBot (𝓝 y) := by
    have hh := ((hf.tendsto _).comp (h₁.comp (tendsto_id.const_mul_atBot hl)))
    simpa [u,f,Function.comp_def,prim] using (hh.const_mul (z*t*p)).const_add y
  have hout : Tendsto u atTop (𝓝 (y+z*t*p*outlet (A W) d)) := by
    have hh := ((hf.tendsto _).comp (h₂.comp (tendsto_id.const_mul_atTop hl)))
    exact (hh.const_mul (z*t*p)).const_add y
  simp only [program,ht,↓reduceDIte,Passes]
  refine ⟨_,⟨u,hin,hout,fun v => ?_⟩,rfl⟩
  simp only [letter,profile_eval]
  exact ⟨hu v,der v⟩


theorem makes_well {Q n : ℕ} (hQ : W.q ≤ Q) :
    Makes Q (n+1) 1 1 (mode (alpha W + beta W)) := by
  let J := outlet (A W)
  let D := operator (A W) (B W)
  let H := model D (alpha W) (beta W) (n+1)
  have g (a : ℝ) (ha : 0 ≤ a) : Run Q 1 (n+1) (H (a • Cw W) J) :=
    (codes W a ha).run (program_fits W a ha hQ)
  let v := J (Cw W)
  have hp : 0 < v := product_pos W
  have e : Makes Q (n+1) 1 1 (fun x => v * mode (alpha W + beta W) x) := by
    refine ⟨by decide,H 0 J,H (Cw W) J,?_,?_,model_diff _ _ _ _ _ _⟩
    · simpa only [zero_smul] using g 0 le_rfl
    · simpa only [one_smul] using g 1 zero_le_one
  simpa only [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] using e.scale v⁻¹

theorem atom {Q n q j : ℕ} (he : Even q) (ho : Odd j) (hq : j < q) (hQ : q ≤ Q) :
    Makes Q (n+1) 1 1 (mode (-3+(j:ℝ)/q)) := by
  obtain ⟨l,hl⟩ := ho
  let W : Well := ⟨q,j-1,he,⟨l,by omega⟩,by omega⟩
  have h : alpha W + beta W = -3+(j:ℝ)/q := by
    dsimp only [alpha,beta,W]
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    ring
  rw [← h]
  exact makes_well W hQ

end Stage

end
end Thirteen.Lie
