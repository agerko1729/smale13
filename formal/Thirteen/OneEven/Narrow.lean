module

public import Thirteen.OneEven.Panel

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (sign)

variable {n : ℕ} {t : ℝ}
theorem Big.npos (h : Big n) : (0:ℝ)<n := by linarith [h.huge]
theorem Big.nlarge (h : Big n) : (1:ℝ) ≤ n := by linarith [h.huge]
theorem Big.hpow (h : Big n) {p : ℕ} (hp : 1 ≤ p) : (1000000000000:ℝ) ≤ (n:ℝ)^p :=
  h.huge.trans (by simpa using pow_le_pow_right₀ h.nlarge hp)

def gap (n p : ℕ) := 1/(n:ℝ)^p
theorem gap_pos (h : Big n) (p : ℕ) : 0 < gap n p := div_pos zero_lt_one (pow_pos h.npos _)
theorem gap_le (h : Big n) {p : ℕ} (hp : 1 ≤ p) : gap n p ≤ 1/1000 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [h.hpow hp])

def squareAt (r : ℝ) (s : Bool) := (r,sign s)
theorem squareAt_mem {r : ℝ} (s : Bool) (hr : r ∈ Icc (-1) 1) :
    squareAt r s ∈ Knobs.square 1 := ⟨hr,abs_le.mp (sign_abs s).le⟩

theorem window_end (s : Bool) (hn : Big n) {p : ℕ} (hp : 1 ≤ p) :
    0 < well s-gap n p ∧ well s+gap n p < 1 := by
  constructor <;> linarith [gap_le hn hp,(well_rng s).1,(well_rng s).2]

theorem dip_tiny (s : Bool) (hn : Big n) (ht : t ∈ Icc 0 2)
    (h : well s+gap n 10 ≤ t) : dip s (n^12) t ≤ 1/1000 := by
  apply dip_small ht
  rw [Nat.cast_pow]
  have h₁ : gap n 10 ≤ |t-well s| := by linarith [le_abs_self (t-well s)]
  have hi := hn.npos
  calc
    _ ≤ (n:ℝ)^2 := by linarith [hn.hpow (by norm_num : 1 ≤ 2)]
    _ = (n:ℝ)^12*gap n 10 := by unfold gap; field_simp
    _ ≤ _ := by gcongr

theorem dip_margin (s : Bool) (hn : Big n) :
    dip s (n^12) (well s+gap n 6) ≤ gap n 5 := by
  have hi := hn.npos
  have ht : well s+gap n 6 ∈ Icc 0 2 :=
    ⟨(add_pos (well_pos s) (gap_pos hn _)).le,by linarith [(window_end s hn (by norm_num : 1 ≤ 6)).2]⟩
  have he := dip_decay s (n^12) ht
  rw [add_sub_cancel_left,abs_of_pos (gap_pos hn 6),Nat.cast_pow] at he
  have heq : (n:ℝ)^12*gap n 6 = n^6 := by unfold gap; field_simp
  rw [heq] at he
  apply le_of_mul_le_mul_right _ (pow_pos hi 6)
  have heq' : gap n 5*(n:ℝ)^6 = n := by unfold gap; field_simp
  rw [heq']
  linarith [hn.huge]

namespace Panel
variable (P : Panel n) (s : Bool) {r : ℝ}

theorem own_rise (hr : r ∈ Icc (-1) 1) :
    1/10 ≤ floor (P.body s (squareAt r s)) (well s+gap n 10) 1 -
      floor (P.body s (squareAt r s)) (well s) 1 := by
  let y := squareAt r s
  have hy := squareAt_mem s hr
  have hv := (window_end s P.big (by norm_num : 1 ≤ 10)).2
  have hu := well_pos s
  have hw := gap_pos P.big 10
  have H₁ : floor (P.body s y) (well s) 1 ≤ -112/100 := by
    have hh := floor_le (P.cont s y) (show well s ∈ Icc (well s) 1 from ⟨le_rfl,by linarith⟩)
    have hd := P.at_well s hy
    change P.body s y (well s) ≤ -917/1000-84/100*height s r at hd
    linarith [(height_range s hr).1]
  have H₂ : -101/100 ≤ floor (P.body s y) (well s+gap n 10) 1 := by
    apply le_floor (P.cont s y) hv.le
    intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨by linarith [ht.1],ht.2⟩
    have h₁ := P.partial_bound s hy ht'
    change -1001/1000 - height s r*blend s n (sign s) t ≤ P.body s y t at h₁
    rw [blend_on] at h₁
    have hh := dip_tiny s P.big ⟨ht'.1,ht.2.trans (by norm_num)⟩ ht.1
    have hg := height_range s hr
    nlinarith [hg.1,hg.2]
  exact (by linarith : 1/10 ≤ floor (P.body s y) (well s+gap n 10) 1-floor (P.body s y) (well s) 1)

theorem own_cost (hr : r ∈ Icc (-1) 1) {m : ℕ} {a b : ℝ} (hab : a < b)
    {f : Family} (hf : f.p (0,squareAt r s) = P.body s (squareAt r s)) :
    ∀ᶠ q in incoming (squareAt r s), (n:ℝ)^10/200 < cost f m 1 a b q := by
  have hi := P.big.npos
  apply lower_cost (incoming_path _) (P.crest s (squareAt_mem s hr) hf) m hab
    (well_pos s).le (le_add_of_nonneg_right (gap_pos P.big _).le)
    (window_end s P.big (by norm_num : 1 ≤ 10)).2 (c := (n:ℝ)^10/10)
  rw [hf,add_sub_cancel_left]
  have H := mul_le_mul_of_nonneg_left (P.own_rise s hr) (pow_pos hi 10).le
  have heq : ((n:ℝ)^10/10)^2*gap n 10 = n^10/100 := by unfold gap; field_simp; ring
  rw [heq]
  linarith [pow_pos hi 10]

end Panel
end Thirteen.Classic.OneEven
