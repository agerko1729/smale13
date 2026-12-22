module

public import Thirteen.OneEven.Blend

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (sign)

/-- A polynomial oscillation with all the saturated points
between the lower controls and the final zero. -/
structure Panel (n : ℕ) where
  big : Big n
  r : Bool → ℝ → ℝ
  smooth : ∀ s, ContDiff ℝ 2 (r s)
  flip : ∀ s t, r (!s) t = -r s t
  zero : ∀ s, r s 0 = 0
  one : ∀ s, r s 1 = 0
  bound : ∀ s t, t ∈ Icc 0 2 → Bound (r s) t 1 n
  near : ∀ s t, t ∈ Icc 0 (1/2) → |r s t| ≤ 1/1000
  far : ∀ s t, t ∈ Ioc 1 2 → |r s t| < 1

namespace Panel
variable {n : ℕ} (P : Panel n) (s : Bool) {t : ℝ}

def base (t : ℝ) := (t-1)*(1-P.r s t)
def mask (t : ℝ) := (1-t)^2*(1-P.r s t^2)
def body (y : Knobs) (t : ℝ) := P.base s t - P.mask s t*bias s n y t
def margin (y : Knobs) (t : ℝ) := 1+(1-t)*(1+P.r s t)*bias s n y t

theorem factor (y : Knobs) (t : ℝ) : P.body s y t = P.base s t*P.margin s y t := by
  unfold body base mask margin
  ring

theorem total (y : Knobs) (t : ℝ) : P.body s y t+P.body (!s) y t = 2*(t-1) := by
  simp only [body,base,mask,P.flip,bias_flip]
  ring

theorem base_sm : ContDiff ℝ 2 (P.base s) :=
  (contDiff_id.sub contDiff_const).mul (contDiff_const.sub (P.smooth s))
theorem mask_sm : ContDiff ℝ 2 (P.mask s) :=
  ((contDiff_const.sub contDiff_id).pow 2).mul (contDiff_const.sub ((P.smooth s).pow 2))
theorem body_sm : ContDiff ℝ 2 (Function.uncurry (P.body s)) :=
  ((P.base_sm s).comp contDiff_snd).sub (((P.mask_sm s).comp contDiff_snd).mul (bias_sm s n))
theorem cont (y : Knobs) : Continuous (P.body s y) :=
  (P.body_sm s).continuous.comp (continuous_const.prodMk continuous_id)

@[simp] theorem body_zero (y : Knobs) : P.body s y 0 = -1 := by simp [body,base,P.zero,bias]
@[simp] theorem body_one (y : Knobs) : P.body s y 1 = 0 := by simp [body,base,mask]

theorem body_d (y : Knobs) : HasDerivAt (P.body s y) 1 1 := by
  have hr := ((P.smooth s).differentiable (by norm_num) 1).hasDerivAt
  have hc : ContDiff ℝ 2 (bias s n y) := (bias_sm s n).comp (contDiff_const.prodMk contDiff_id)
  have hd := (hc.differentiable (by norm_num) 1).hasDerivAt
  have he := hasDerivAt_id' (1:ℝ)
  refine (((he.sub_const 1).mul (hr.const_sub 1)).sub
    ((((he.const_sub 1).pow 2).mul ((hr.pow 2).const_sub 1)).mul hd)).congr_deriv ?_
  simp [P.one]

theorem margin_rng {y : Knobs} (hy : y ∈ Knobs.square 1) (ht : t ∈ Icc 0 2) :
    P.margin s y t ∈ Icc (1/20) 2 := by
  have h₁ : |1-t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have h₂ : |1+P.r s t| ≤ 2 := by linarith [abs_add_le 1 (P.r s t),(P.bound s _ ht).value,abs_one (α := ℝ)]
  have h₃ := bias_bound s P.big hy ht
  have h₄ : |(1-t)*(1+P.r s t)*bias s n y t| ≤ 1*2*(46/100) := by
    rw [abs_mul,abs_mul]
    gcongr
  unfold margin
  constructor <;> linarith [(abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem mask_rng (ht : t ∈ Icc 0 2) : P.mask s t ∈ Icc 0 1 := by
  have h₁ := abs_le.mp (P.bound s _ ht).value
  have h₂ : 0 ≤ 1-P.r s t^2 := by nlinarith [h₁.1,h₁.2]
  have h₃ : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  exact ⟨mul_nonneg (sq_nonneg _) h₂,(mul_le_of_le_one_left h₂ h₃).trans (by nlinarith)⟩

theorem body_le {y : Knobs} (hy : y ∈ Knobs.square 1) (ht : t ∈ Icc 0 1) :
    P.body s y t ≤ 0 := by
  have ht' : t ∈ Icc 0 2 := ⟨ht.1,ht.2.trans (by norm_num)⟩
  rw [P.factor]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2)
      (sub_nonneg.mpr ((le_abs_self _).trans (P.bound s _ ht').value)))
    (by linarith [(P.margin_rng s hy ht').1])

theorem body_ge {y : Knobs} (hy : y ∈ Knobs.square 1) (ht : t ∈ Icc 0 1) :
    2*(t-1) ≤ P.body s y t := by linarith [P.body_le (!s) hy ht,P.total s y t]

/-- The depth at an assigned depression and the partial lower bound
away from that depression. -/
theorem at_well {y : Knobs} (hy : y ∈ Knobs.square 1) :
    P.body s y (well s) ≤ -917/1000-(84/100)*height s y.1 := by
  have ht := well_mem s
  have h₀ := (well_rng s).2
  have hH := abs_le.mp (P.near s (well s) ⟨ht.1,by linarith⟩)
  have ha := height_range s hy.1
  have hb := height_range (!s) hy.1
  have hc := blend_opposite s P.big y.2
  have hb' : height s y.1-1/1000 ≤ bias s n y (well s) := by
    unfold bias
    rw [blend_well]
    nlinarith [hb.1,hb.2,blend_nn (!s) n y.2 ht]
  have hbase : P.base s (well s) ≤ -918/1000 := by
    unfold base
    nlinarith [hH.1,hH.2]
  have hmask : 84/100 ≤ P.mask s (well s) := by
    have h₁ : 845/1000 ≤ (1-well s)^2 := by nlinarith
    have h₂ : 999/1000 ≤ 1-P.r s (well s)^2 := by nlinarith [hH.1,hH.2]
    unfold mask
    nlinarith
  unfold body
  nlinarith [ha.1]

theorem partial_bound {y : Knobs} (hy : y ∈ Knobs.square 1) (ht : t ∈ Icc 0 1) :
    -1001/1000 - height s y.1*blend s n y.2 t ≤ P.body s y t := by
  have ht' : t ∈ Icc 0 2 := ⟨ht.1,by linarith [ht.2]⟩
  have h (r : Bool) : 0 ≤ height r y.1*blend r n y.2 t :=
    mul_nonneg (by linarith [(height_range r hy.1).1]) (blend_nn _ _ _ ht')
  rcases le_total t (1/2) with h₁ | h₁
  · have H := abs_le.mp (P.near s _ ⟨ht.1,h₁⟩)
    have hb : -1001/1000 ≤ P.base s t := by
      unfold base
      nlinarith [H.1,H.2,ht.1]
    have he := P.mask_rng s ht'
    have hh := mul_le_mul_of_nonneg_right he.2 (h s)
    have hh' := mul_nonneg he.1 (h (!s))
    unfold body bias
    linarith
  · linarith [P.body_ge s hy ht,h s]

theorem deep {y : Knobs} (hy : y ∈ Knobs.square 1) :
    floor (P.body s y) 0 1 < -11/10 := by
  have he := floor_le (P.cont s y) (show well s ∈ Icc 0 1 from
    ⟨(well_pos s).le,by linarith [(well_rng s).2]⟩)
  linarith [P.at_well s hy,(height_range s hy.1).1]

theorem level {r : ℝ} (hr : r ∈ Icc (-1) 1) :
    floor (P.body (!s) (sign s,r)) 0 1 < floor (P.body s (sign s,r)) 0 1 := by
  let y := (sign s,r)
  have hy : y ∈ Knobs.square 1 := ⟨abs_le.mp (sign_abs s).le,hr⟩
  have hi : height s y.1 = 1/4 := by cases s <;> norm_num [height,y]
  have hj : height (!s) y.1 = 9/20 := by cases s <;> norm_num [height,y]
  have h₁ : floor (P.body (!s) y) 0 1 < -127/100 := by
    have he := floor_le (P.cont (!s) y) (show well (!s) ∈ Icc 0 1 from
      ⟨(well_pos _).le,by linarith [(well_rng (!s)).2]⟩)
    linarith [P.at_well (!s) hy]
  have h₂ : -127/100 ≤ floor (P.body s y) 0 1 := by
    apply le_floor (P.cont s y) zero_le_one
    intro t ht
    have h := P.partial_bound s hy ht
    rw [hi] at h
    linarith [(blend_range s P.big y.2 (t := t) ⟨ht.1,by linarith [ht.2]⟩).2]
  exact h₁.trans_le h₂

theorem tilt (u v r t : ℝ) : P.body true (v,r) t - P.body true (u,r) t =
    (v-u)/10 * P.mask true t * (blend true n r t+blend false n r t) := by
  simp only [body,bias,height,Wells.sign_true,Wells.sign_false,Bool.not_true]
  ring

theorem rises {u v r : ℝ} (hu : u ≤ v) (ht : t ∈ Icc 0 2) :
    P.body true (u,r) t ≤ P.body true (v,r) t ∧ P.body false (v,r) t ≤ P.body false (u,r) t := by
  have he := P.total true (v,r) t
  have he' := P.total true (u,r) t
  simp only [Bool.not_true] at he he'
  have h₁ : 0 ≤ P.body true (v,r) t - P.body true (u,r) t := by
    rw [P.tilt]
    exact mul_nonneg (mul_nonneg (by linarith) (P.mask_rng _ ht).1)
      (add_nonneg (blend_nn _ _ _ ht) (blend_nn _ _ _ ht))
  constructor <;> linarith

theorem rising {u v r : ℝ} (hu : u < v) (ht : t ∈ Ioc 1 2) :
    P.body true (u,r) t < P.body true (v,r) t := by
  have hh := abs_lt.mp (P.far true t ht)
  have hm : 0 < P.mask true t := mul_pos (sq_pos_of_ne_zero (by linarith [ht.1]))
    (by nlinarith [hh.1,hh.2])
  have ht' : t ∈ Ioc 0 2 := ⟨zero_lt_one.trans ht.1,ht.2⟩
  rw [← sub_pos,P.tilt]
  exact mul_pos (mul_pos (by linarith) hm) (add_pos (blend_pos _ _ _ ht') (blend_pos _ _ _ ht'))

theorem crest {y : Knobs} (hy : y ∈ Knobs.square 1) {f : Family}
    (hf : f.p (0,y) = P.body s y) : Crest f y 1 := by
  refine ⟨zero_lt_one,by norm_num,?_,?_⟩
  · rw [hf,body_zero]
    linarith [P.deep s hy]
  · rw [Family.v,hf,(P.body_d s y).deriv]

end Panel
end Thirteen.Classic.OneEven
