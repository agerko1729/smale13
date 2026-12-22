module

public import Thirteen.OneEven.Shield

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

def flat (m : ℕ) := 2*m+6
def sites (n : ℕ) := 2*(n+1)
def scale (m n : ℕ) := 1000000000000*flat m*(sites n+2)
def totalScale (m n : ℕ) := (scale m n)^6

variable {n : ℕ}
abbrev Barrier (n : ℕ) := (Site n) ⊕ Bool
def blocked : Barrier n → ℝ
  | Sum.inl j => -mark j
  | Sum.inr s => arg s 1

theorem blocked_gap (i : Site n) (j : Barrier n) : 1/20 ≤ |mark i-blocked j| := by
  cases j with
  | inl j => simpa [blocked] using mark_gap i j
  | inr j => exact peak_gap i j

theorem blocked_bound (j : Barrier n) : |blocked j| ≤ 32 := by
  cases j with
  | inl j => simpa [blocked] using mark_bound j
  | inr s => exact (arg_bound _ (by norm_num)).value

theorem flat_pos (m : ℕ) : 0 < flat m := by unfold flat; omega
theorem sites_pos (n : ℕ) : 0 < sites n := by unfold sites; omega
theorem sites_card (n : ℕ) : Fintype.card (Site n) = sites n := by simp [sites,Site]
theorem blocked_card (n : ℕ) : Fintype.card (Barrier n) = sites n+2 := by simp [Barrier,sites,Site]

theorem scale_big (m n : ℕ) : Big (scale m n) := by
  unfold Big scale
  have h := flat_pos m
  have h' := sites_pos n
  nlinarith
theorem total_big (m n : ℕ) : Big (totalScale m n) :=
  (scale_big m n).mono (Nat.le_self_pow (by decide) _)

def knot (m : ℕ) (i : Site n) (x : ℝ) :=
  bell (scale m n) (x-mark i) *
    ∏ j : Barrier n, (shield (scale m n) (mark i) (blocked j) x)^flat m

theorem knot_sm (m : ℕ) (i : Site n) : ContDiff ℝ 2 (knot m i) := by
  have hb : ContDiff ℝ 2 (fun x : ℝ => bell (scale m n) (x-mark i)) :=
    (bell_smooth (scale m n)).comp (contDiff_id.sub contDiff_const)
  have hs (j : Barrier n) := (shield_sm (scale m n) (mark i) (blocked j)).pow (flat m)
  exact hb.mul (contDiff_prod fun j _ => hs j)

@[simp] theorem knot_self (m : ℕ) (i : Site n) : knot m i (mark i) = 1 := by simp [knot]

theorem knot_blocked (m : ℕ) (i : Site n) (j : Barrier n) : knot m i (blocked j) = 0 := by
  have h : mark i ≠ blocked j := by
    intro e
    have := blocked_gap i j
    simp [e] at this
    linarith
  unfold knot
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [shield_zero _ h,zero_pow (flat_pos m).ne']

theorem knot_nn (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) : 0 ≤ knot m i x :=
  mul_nonneg (bell_range _ (sub_bound hx (mark_bound i))).1
    (Finset.prod_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _)

theorem shielded (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) :
    Bound (fun x => ∏ j : Barrier n, (shield (scale m n) (mark i) (blocked j) x)^flat m)
      x 1 ((sites n+2)*(flat m*(10000000*(scale m n:ℝ)))) := by
  have h := Bound.prod (Finset.univ : Finset (Barrier n)) (fun j _ =>
    (shield_bound (scale_big m n) hx (mark_bound i) (blocked_bound j) (blocked_gap i j)).pow (flat m))
  simpa only [Finset.card_univ,blocked_card,Nat.cast_add,Nat.cast_ofNat] using h

theorem knot_low (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) :
    knot m i x ≤ bell (scale m n) (x-mark i) :=
  mul_le_of_le_one_right (bell_range _ (sub_bound hx (mark_bound i))).1
    ((le_abs_self _).trans (shielded m i hx).value)

theorem knot_bound (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) :
    Bound (knot m i) x 1 ((scale m n:ℝ)^2) := by
  have hi := (bell_shift (scale_big m n).one (sub_bound hx (mark_bound i))).mul (shielded m i hx)
  have hh : ((sites n:ℝ)+2)*(flat m:ℝ)*10000000 = scale m n/100000 := by
    unfold scale
    push_cast
    ring
  have hs := (scale_big m n).huge
  refine hi.mono (by norm_num) ?_
  rw [mul_one,one_mul,←mul_assoc,←mul_assoc,hh]
  nlinarith

theorem knot_le (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) :
    knot m i x ≤ 1 := (le_abs_self _).trans (knot_bound m i hx).value

theorem knot_lt (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 32) (h : x ≠ mark i) :
    knot m i x < 1 := (knot_low m i hx).trans_lt
  (bell_lt _ (sub_bound hx (mark_bound i)) (sub_ne_zero.mpr h))

theorem knot_small (m : ℕ) (i : Site n) {x : ℝ} (hx : |x| ≤ 1) :
    knot m i x ≤ 512/(scale m n:ℝ) := by
  have hx' : |x| ≤ 32 := hx.trans (by norm_num)
  have hr : 1/8 ≤ |x-mark i| := by
    have h := abs_sub_abs_le_abs_sub (mark i) x
    rw [abs_sub_comm] at h
    linarith [mark_large i]
  have hb := sub_bound hx' (mark_bound i)
  have hp : 0 < (scale m n:ℝ) := by linarith [(scale_big m n).huge]
  apply le_trans (knot_low m i hx')
  apply (le_div_iff₀ hp).mpr
  have H := mul_le_mul_of_nonneg_left hr (mul_nonneg (bell_range (scale m n) hb).1 hp.le)
  linarith [bell_decay (scale m n) hb]

end Thirteen.Classic.OneEven
