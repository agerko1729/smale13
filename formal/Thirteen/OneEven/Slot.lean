module

public import Thirteen.OneEven.Plate

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

variable {m n : ℕ} {x : ℝ}

def spare (m : ℕ) (i : Site n) (x : ℝ) := ∏ j ∈ Finset.univ.erase i, hold m j x
def raw (m : ℕ) (i : Site n) (x : ℝ) := knot m i x*spare m i x
def slot (m : ℕ) (i : Site n) (x : ℝ) := raw m i x / raw m i (mark i)

theorem rest_split (m : ℕ) (i : Site n) (x : ℝ) : rest m n x = spare m i x*hold m i x :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

theorem spare_sm (m : ℕ) (i : Site n) : ContDiff ℝ 2 (spare m i) := contDiff_prod fun j _ => hold_sm m j
theorem raw_sm (m : ℕ) (i : Site n) : ContDiff ℝ 2 (raw m i) := (knot_sm m i).mul (spare_sm m i)
theorem slot_sm (m : ℕ) (i : Site n) : ContDiff ℝ 2 (slot m i) := (raw_sm m i).div_const _

theorem spare_range (m : ℕ) (i : Site n) (hx : |x| ≤ 32) : spare m i x ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun j _ => (hold_range m j hx).1),
   Finset.prod_le_one₀ (fun j _ => (hold_range m j hx).1) (fun j _ => (hold_range m j hx).2)⟩
theorem raw_pos (m : ℕ) (i : Site n) : 0 < raw m i (mark i) := by
  rw [raw,knot_self,one_mul]
  apply Finset.prod_pos
  intro j hj
  exact hold_pos m j (mark_bound i) (fun e => (Finset.mem_erase.mp hj).1 (mark_inj e.symm))

@[simp] theorem slot_self (m : ℕ) (i : Site n) : slot m i (mark i) = 1 :=
  div_self (raw_pos m i).ne'
theorem slot_blocked (m : ℕ) (i : Site n) (j : Barrier n) : slot m i (blocked j) = 0 := by
  simp [slot,raw,knot_blocked]
@[simp] theorem slot_summit (m : ℕ) (i : Site n) (s : Bool) : slot m i (arg s 1) = 0 :=
  slot_blocked m i (Sum.inr s)
@[simp] theorem slot_opp (m : ℕ) (i j : Site n) : slot m i (-mark j) = 0 :=
  slot_blocked m i (Sum.inl j)
theorem slot_else (m : ℕ) {i j : Site n} (h : j ≠ i) : slot m j (mark i) = 0 := by
  have h' : spare m j (mark i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩) (hold_self m i)
  simp [slot,raw,h']

theorem slot_nn (m : ℕ) (i : Site n) (hx : |x| ≤ 32) : 0 ≤ slot m i x :=
  div_nonneg (mul_nonneg (knot_nn m i hx) (spare_range m i hx).1) (raw_pos m i).le

/-- All the oppositely signed contributions fit under the residual gap. -/
theorem slot_le (m : ℕ) (i : Site n) (hx : |x| ≤ 32) :
    slot m i (-x) ≤ (1-wave m n x) / raw m i (mark i) := by
  have hx' : |-x| ≤ 32 := by simpa using hx
  apply div_le_div_of_nonneg_right _ (raw_pos m i).le
  have h₁ := mul_le_of_le_one_right (knot_nn m i hx') (spare_range m i hx').2
  have h₂ := mul_le_of_le_one_left (hold_range m i hx').1 (spare_range m i hx').2
  unfold raw wave
  rw [rest_split m i (-x)]
  linarith [hold_le m i hx',(rest_range m n hx).1]

end Thirteen.Classic.OneEven
