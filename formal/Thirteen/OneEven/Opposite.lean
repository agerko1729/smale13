module

public import Thirteen.OneEven.Narrow

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (sign)

variable {a b c d e : ℝ} {f g : ℝ → ℝ}

/-- A narrow positive perturbation does not force the running minimum
to rise beyond the slower profile’s variation and the final perturbation. -/
theorem floor_delta (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (hbc : b ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcomp : ∀ t ∈ Icc a b, g t ≤ f t) (hb : f b ≤ g b+e)
    (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t ∧ |deriv g t| ≤ d) :
    floor f b c-floor f a c ≤ d*(b-a)+e := by
  obtain ⟨u,hu,heq,_⟩ := attained hf (hab.trans hbc)
  rcases le_total b u with hh | hh
  · have H := floor_le hf ⟨hh,hu.2⟩
    linarith [mul_nonneg hd (sub_nonneg.mpr hab)]
  · have H := floor_le hf (show b ∈ Icc b c from ⟨le_rfl,hbc⟩)
    have h₁ := hcomp u ⟨hu.1,hh⟩
    have h₂ := delta_const (k := d) hh hg.continuousOn (by
      intro t ht
      obtain ⟨h₁,h₂⟩ := h t ⟨hu.1.trans ht.1.le,ht.2.le⟩
      exact ⟨_,h₁.hasDerivAt,h₂⟩)
    linarith [le_abs_self (g b-g u),mul_le_mul_of_nonneg_left hu.1 hd]

namespace Panel
variable {n : ℕ} (P : Panel n) (s : Bool) {r t : ℝ}

def slowPart (r t : ℝ) := P.base (!s) t-P.mask (!s) t*(height (!s) r*dip (!s) n t)
def fastPart (r t : ℝ) := P.mask (!s) t*(height s r*dip s (n^12) t)

theorem pieces (r : ℝ) :
    P.body (!s) (squareAt r s) = fun t => P.slowPart s r t+P.fastPart s r t := by
  ext t
  simp only [body,squareAt,bias,Bool.not_not,blend_on,blend_off,slowPart,fastPart]
  ring

theorem slowCont (r : ℝ) : Continuous (P.slowPart s r) :=
  (P.base_sm _).continuous.sub ((P.mask_sm _).continuous.mul (continuous_const.mul (dip_sm _ _).continuous))

theorem shape_bound (ht : t ∈ Icc 0 2) :
    Bound (P.base s) t 2 (2+n) ∧ Bound (P.mask s) t 1 (2+2*n) := by
  have ht' : |t-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have h₁ : Bound (fun t => t-1) t 1 1 := Bound.ofd ((hasDerivAt_id' t).sub_const 1) ht' (by norm_num)
  have h₂ : Bound (fun t => 1-t) t 1 1 :=
    Bound.ofd ((hasDerivAt_id' t).const_sub 1) (by rwa [abs_sub_comm]) (by norm_num)
  have hc : Bound (fun _ => (1:ℝ)) t 1 0 := Bound.const _ (by norm_num)
  have hr := P.bound s t ht
  have hn := hr.pow 2
  have he := hn.one_sub (sq_nonneg _) (by linarith [le_abs_self (P.r s t^2),hn.value])
  constructor
  · exact (h₁.mul (hc.sub hr)).mono (by norm_num) (by norm_num)
  · exact ((h₂.pow 2).mul he).mono (by norm_num) (by norm_num)

theorem slow_bound (hr : r ∈ Icc (-1) 1) (ht : t ∈ Icc 0 2) :
    Bound (P.slowPart s r) t 5 (200000*n) := by
  have hs := P.shape_bound (!s) ht
  have hw : |height (!s) r| ≤ 1 := by
    rw [abs_le]
    have hh := height_range (!s) hr
    constructor <;> linarith [hh.1,hh.2]
  have h := hs.1.sub (hs.2.mul ((dip_bound (!s) P.big ht).scale hw))
  exact h.mono (by norm_num) (by linarith [P.big.huge])

theorem fast_bound (hr : r ∈ Icc (-1) 1) (ht : t ∈ Icc 0 2)
    {c : ℝ} (hd : Bound (dip s (n^12)) t 2 c) :
    Bound (P.fastPart s r) t 2 (10*n+c) := by
  have hs := P.shape_bound (!s) ht
  have hw : |height s r| ≤ 1 := by
    rw [abs_le]
    have hh := height_range s hr
    constructor <;> linarith [hh.1,hh.2]
  exact (hs.2.mul (hd.scale hw)).mono (by norm_num) (by linarith [P.big.huge])

theorem fast_range (hr : r ∈ Icc (-1) 1) (ht : t ∈ Icc 0 2) :
    P.fastPart s r t ∈ Icc 0 (dip s (n^12) t) := by
  have h := P.mask_rng (!s) ht
  have hh := height_range s hr
  have h₁ : P.mask (!s) t * height s r ∈ Icc 0 1 := by
    constructor <;> nlinarith [h.1,h.2,hh.1,hh.2]
  have h₂ := (dip_range s P.big.twelve ht).1
  unfold fastPart
  rw [← mul_assoc]
  exact ⟨mul_nonneg h₁.1 h₂,mul_le_of_le_one_left h₂ h₁.2⟩

include P in
theorem growth {p : ℕ} (hp : 1 ≤ p) :
    200000*(n:ℝ)+10*n+250000*n^p ≤ n^(p+1)-1 := by
  have hi := P.big.nlarge
  have h := pow_le_pow_right₀ hi hp
  rw [pow_one] at h
  rw [pow_succ]
  nlinarith [P.big.huge]

theorem slope_big (hr : r ∈ Icc (-1) 1) (ht : t ∈ Icc 0 2) :
    |deriv (P.body (!s) (squareAt r s)) t| ≤ (n:ℝ)^13-1 := by
  rw [P.pieces]
  have hd := dip_bound s P.big.twelve ht
  rw [Nat.cast_pow] at hd
  have h := ((P.slow_bound s hr ht).add (P.fast_bound s hr ht hd)).slope
  have hh := P.growth (p := 12) (by decide)
  norm_num only [Nat.reduceAdd] at hh
  linarith [pow_nonneg P.big.npos.le 12]

theorem slope_small (hr : r ∈ Icc (-1) 1) (ht : t ∈ Icc 0 2)
    (hx : t < well s-gap n 6 ∨ well s+gap n 6 < t) :
    |deriv (P.body (!s) (squareAt r s)) t| ≤ (n:ℝ)^7-1 := by
  rw [P.pieces]
  have hh : gap n 6 ≤ |t-well s| := by
    rcases hx with h | h <;> linarith [le_abs_self (t-well s),neg_le_abs (t-well s)]
  have h : 1 ≤ (n:ℝ)^6*|t-well s| := by
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos P.big.npos _)).mp hh
  have hd := dip_far P.big.twelve ht (one_le_pow₀ P.big.nlarge) h
  have he := ((P.slow_bound s hr ht).add (P.fast_bound s hr ht hd)).slope
  exact he.trans (by simpa only [Nat.reduceAdd,add_assoc] using P.growth (p := 6) (by decide))

theorem small_rise (hr : r ∈ Icc (-1) 1) :
    floor (P.body (!s) (squareAt r s)) (well s+gap n 6) 1 -
      floor (P.body (!s) (squareAt r s)) (well s-gap n 6) 1 ≤ gap n 4 := by
  let u := well s-gap n 6
  let v := well s+gap n 6
  have he := window_end s P.big (by decide : 1 ≤ 6)
  have h₀ : 0 < u := he.1
  have h₁ : v < 1 := he.2
  have hh : u ≤ v := by unfold u v; linarith [gap_pos P.big 6]
  have ht : Icc u v ⊆ Icc 0 2 := Icc_subset_Icc h₀.le (by linarith)
  have hi := P.big.npos
  have hb := floor_delta (P.cont (!s) (squareAt r s)) (P.slowCont s r) hh h₁.le
    (d := 200000*n) (by positivity) (gap_pos P.big 5).le (by
      intro t h
      rw [P.pieces]
      exact le_add_of_nonneg_right (P.fast_range s hr (ht h)).1) (by
      rw [P.pieces]
      exact add_le_add_right ((P.fast_range s hr (ht ⟨hh,le_rfl⟩)).2.trans (dip_margin s P.big)) _) (by
      intro t h
      have h' := P.slow_bound s hr (ht h)
      exact ⟨h'.df,h'.slope⟩)
  apply hb.trans
  rw [show v-u = 2*gap n 6 by unfold v u; ring]
  unfold gap
  field_simp
  linarith [P.big.huge]

theorem other_cost (hr : r ∈ Icc (-1) 1) {m : ℕ} {a b : ℝ} (hab : a < b)
    {f : Family} (hf : f.p (0,squareAt r s) = P.body (!s) (squareAt r s)) :
    ∀ᶠ q in incoming (squareAt r s), cost f m 1 a b q < (n:ℝ)^10/200 := by
  let y := squareAt r s
  have hy := squareAt_mem s hr
  have hi := P.big.npos
  have he := window_end s P.big (by decide : 1 ≤ 6)
  apply upper_cost (incoming_path _) (P.crest (!s) hy hf) m hab he.1.le
    (by linarith [gap_pos P.big 6]) he.2 (B := (n:ℝ)^7-1) (c := (n:ℝ)^13-1)
    (sub_nonneg.mpr (one_le_pow₀ P.big.nlarge))
  · intro t ht hx
    rw [Family.v,hf]
    exact P.slope_small s hr ht hx
  · intro t ht
    rw [Family.v,hf]
    exact P.slope_big s hr ⟨by linarith [he.1,ht.1],by linarith [he.2,ht.2]⟩
  · rw [hf,P.body_one,sub_add_cancel,sub_add_cancel]
    have hh : -2 ≤ floor (P.body (!s) (squareAt r s)) 0 1 :=
      le_floor (P.cont (!s) y) zero_le_one (fun t ht => by linarith [P.body_ge (!s) hy ht,ht.1])
    calc
      _ ≤ (n:ℝ)^7*2+n^13*gap n 4 := by
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (pow_pos hi _).le)
          (mul_le_mul_of_nonneg_left (P.small_rise s hr) (pow_pos hi _).le)
      _ = (n:ℝ)^7*2+n^9 := by unfold gap; field_simp
      _ < _ := by
        have hh' := pow_le_pow_right₀ P.big.nlarge (by decide : 7 ≤ 9)
        have h₁ : 3*(n:ℝ)^9 < n^10/200 := by
          rw [show (n:ℝ)^10 = n*n^9 by ring]
          nlinarith only [P.big.huge,pow_pos hi 9]
        linarith

end Panel
end Thirteen.Classic.OneEven
