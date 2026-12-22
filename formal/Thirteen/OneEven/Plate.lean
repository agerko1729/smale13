module

public import Thirteen.OneEven.Knot
public import Thirteen.OneEven.Panel

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

variable {m n : ℕ} {x : ℝ}

def hold (m : ℕ) (i : Site n) (x : ℝ) := (1-knot m i x)^flat m
def rest (m n : ℕ) (x : ℝ) := ∏ i : Site n, hold m i x
def wave (m n : ℕ) (x : ℝ) := rest m n (-x) - rest m n x

theorem hold_sm (m : ℕ) (i : Site n) : ContDiff ℝ 2 (hold m i) :=
  (contDiff_const.sub (knot_sm m i)).pow _
theorem rest_sm (m n : ℕ) : ContDiff ℝ 2 (rest m n) := contDiff_prod fun i _ => hold_sm m i
theorem wave_sm (m n : ℕ) : ContDiff ℝ 2 (wave m n) :=
  ((rest_sm m n).comp contDiff_id.neg).sub (rest_sm m n)

theorem hold_range (m : ℕ) (i : Site n) (hx : |x| ≤ 32) : hold m i x ∈ Icc 0 1 := by
  have hh := sub_nonneg.mpr (knot_le m i hx)
  exact ⟨pow_nonneg hh _,pow_le_one₀ hh (by linarith [knot_nn m i hx])⟩

theorem hold_pos (m : ℕ) (i : Site n) (hx : |x| ≤ 32) (hi : x ≠ mark i) :
    0 < hold m i x := pow_pos (sub_pos.mpr (knot_lt m i hx hi)) _
theorem hold_le (m : ℕ) (i : Site n) (hx : |x| ≤ 32) :
    hold m i x ≤ 1-knot m i x := by
  have hh := sub_nonneg.mpr (knot_le m i hx)
  have hh' : 1-knot m i x ≤ 1 := by linarith [knot_nn m i hx]
  simpa only [hold,pow_one] using pow_le_pow_of_le_one hh hh' (flat_pos m)
@[simp] theorem hold_self (m : ℕ) (i : Site n) : hold m i (mark i) = 0 := by
  simp [hold,(flat_pos m).ne']

theorem rest_range (m n : ℕ) (hx : |x| ≤ 32) : rest m n x ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (hold_range m i hx).1),
   Finset.prod_le_one₀ (fun i _ => (hold_range m i hx).1) (fun i _ => (hold_range m i hx).2)⟩
theorem rest_pos (m n : ℕ) (hx : |x| ≤ 32) (hi : ∀ i : Site n, x ≠ mark i) :
    0 < rest m n x := Finset.prod_pos fun i _ => hold_pos m i hx (hi i)
@[simp] theorem rest_self (m : ℕ) (i : Site n) : rest m n (mark i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (hold_self m i)
theorem rest_blocked (m : ℕ) (j : Barrier n) : rest m n (blocked j) = 1 := by
  simp [rest,hold,knot_blocked]

theorem hold_bound (m : ℕ) (i : Site n) (hx : |x| ≤ 32) :
    Bound (hold m i) x 1 (flat m*(scale m n:ℝ)^2) :=
  ((knot_bound m i hx).one_sub (knot_nn m i hx) ((knot_le m i hx).trans (by norm_num))).pow _

theorem scale_covers (m n : ℕ) : sites n*flat m ≤ scale m n := by
  unfold scale
  nlinarith [flat_pos m,sites_pos n]

theorem rest_bound (m n : ℕ) (hx : |x| ≤ 32) :
    Bound (rest m n) x 1 ((scale m n:ℝ)^3) := by
  have h := Bound.prod (Finset.univ : Finset (Site n)) fun i _ => hold_bound m i hx
  rw [Finset.card_univ,sites_card] at h
  have hs : (sites n:ℝ)*flat m ≤ scale m n := by exact_mod_cast scale_covers m n
  refine h.mono le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (scale m n:ℝ))]

private theorem pow_loss {x : ℝ} (hx : x ∈ Icc 0 1) (n : ℕ) : 1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith [pow_le_one₀ (n := n) hx.1 hx.2,hx.2]

private theorem prod_loss {ι : Type*} (s : Finset ι) {f : ι → ℝ} {a : ℝ}
    (h : ∀ i, f i ∈ Icc 0 1) (hh : ∀ i, 1-f i ≤ a) : 1-∏ i ∈ s, f i ≤ s.card*a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s he ih =>
    rw [Finset.prod_insert he,Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    have hs : ∏ i ∈ s, f i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)
    nlinarith [(h i).2,hh i]

theorem rest_small (m n : ℕ) (hx : |x| ≤ 1) : 1 - 1/1000 ≤ rest m n x := by
  have hk : |x| ≤ 32 := hx.trans (by norm_num)
  have hf (i : Site n) : 1 - hold m i x ≤ flat m * (512/(scale m n:ℝ)) := by
    have he : 1 - knot m i x ∈ Icc 0 1 := ⟨sub_nonneg.mpr (knot_le m i hk),by linarith [knot_nn m i hk]⟩
    have h₁ := pow_loss he (flat m)
    unfold hold
    linarith [mul_le_mul_of_nonneg_left (knot_small m i hx) (Nat.cast_nonneg (α := ℝ) (flat m))]
  have hh := prod_loss Finset.univ (fun i => hold_range m i hk) hf
  rw [Finset.card_univ,sites_card] at hh
  have he : (sites n:ℝ)*(flat m * (512/(scale m n:ℝ))) ≤ 1/1000 := by
    have hp : 0 < (scale m n:ℝ) := by linarith [(scale_big m n).huge]
    field_simp
    unfold scale
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (flat m),Nat.cast_nonneg (α := ℝ) (sites n)]
  unfold rest
  linarith

@[simp] theorem wave_neg (m n : ℕ) (x : ℝ) : wave m n (-x) = -wave m n x := by
  simp [wave]

theorem wave_le (m n : ℕ) (hx : |x| ≤ 32) : |wave m n x| ≤ 1 := by
  have h₁ := rest_range m n hx
  have h₂ := rest_range m n (x := -x) (by simpa using hx)
  rw [wave,abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem wave_lt (m n : ℕ) (hx : |x| ≤ 32) (hi : ∀ i : Site n, x ≠ mark i) :
    wave m n x < 1 := by
  have h₁ := rest_pos m n hx hi
  have h₂ := rest_range m n (x := -x) (by simpa using hx)
  unfold wave
  linarith [h₂.2]

@[simp] theorem wave_self (m : ℕ) (i : Site n) : wave m n (mark i) = 1 := by
  have h := rest_blocked m (Sum.inl i)
  simpa only [wave,rest_self,sub_zero,blocked] using h

theorem wave_one (m n : ℕ) (s : Bool) : wave m n (arg s 1) = 0 := by
  have h := rest_blocked m (Sum.inr s : Barrier n)
  have h' := rest_blocked m (Sum.inr (!s) : Barrier n)
  simp only [blocked,arg_flip] at h h'
  simp only [wave,h,h',sub_self]

def plate (m n : ℕ) : Panel (totalScale m n) where
  big := total_big m n
  r s t := wave m n (arg s t)
  smooth s := (wave_sm m n).comp (arg_sm s)
  flip s t := by simp
  zero s := by simp [arg,wave]
  one s := wave_one _ _ _
  bound s t ht := by
    have h₁ := arg_bound s ht
    have h₂ := arg_bound (!s) ht
    have hh := ((rest_bound m n h₂.value).comp h₂).sub ((rest_bound m n h₁.value).comp h₁)
    simp only [arg_flip] at hh
    refine hh.relax (wave_le m n h₁.value) ?_
    rw [totalScale,Nat.cast_pow,show (scale m n:ℝ)^6 = ((scale m n:ℝ)^3)^2 by ring]
    have h : (80:ℝ) ≤ (scale m n:ℝ)^3 := by
      have h' := (scale_big m n).huge
      have := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ scale m n) (by decide : 1 ≤ 3)
      linarith
    nlinarith
  near s t ht := by
    have h : |arg s t| ≤ 1 := by
      rw [arg_abs,abs_of_nonneg (z_nn ht.1),←z_half]
      exact z_mono.monotoneOn ht.1 (by norm_num) ht.2
    have h' : |-arg s t| ≤ 1 := by simpa using h
    rw [wave,abs_le]
    constructor <;> linarith [rest_small m n h,rest_small m n h',
      (rest_range m n (h.trans (by norm_num))).2,(rest_range m n (h'.trans (by norm_num))).2]
  far s t ht := by
    have h (u : Bool) : wave m n (arg u t) < 1 := by
      refine wave_lt m n (arg_bound u ⟨by linarith [ht.1],ht.2⟩).value ?_
      intro i he
      have h' := arg_eq_mark (by linarith [ht.1]) he
      linarith [h'.2,ht.1,(center_rng i).2]
    rw [abs_lt]
    have he := h (!s)
    rw [arg_flip,wave_neg] at he
    exact ⟨by linarith,h s⟩

end Thirteen.Classic.OneEven
