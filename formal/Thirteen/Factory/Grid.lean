module

public import Thirteen.Tuning.Model
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells

/-- Descending cells for the letters, plus a spare cell so the set is nonempty. -/
def gate (n i : ℕ) := (1-(i : ℝ)/((n:ℝ)+1))/8

@[simp] theorem gate_zero (n : ℕ) : gate n 0 = 1/8 := by simp [gate]
@[simp] theorem gate_end (n : ℕ) : gate n (n+1) = 0 := by
  simp [gate,show (n:ℝ)+1 ≠ 0 by positivity]

theorem gate_anti (n : ℕ) : StrictAnti (gate n) := by
  intro i j h
  unfold gate
  gcongr

def cell {n : ℕ} (i : Fin (n+1)) := Icc (gate n (i.val+1)) (gate n i.val)

def center {n : ℕ} (i : Fin (n+1)) := (gate n (i.val+1) + gate n i.val)/2

theorem center_inner {n : ℕ} (i : Fin (n+1)) :
    center i ∈ Ioo (gate n (i.val+1)) (gate n i.val) := by
  unfold center
  have h := gate_anti n (Nat.lt_succ_self i.val)
  constructor <;> linarith

theorem cell_bounds {n : ℕ} (i : Fin (n+1)) :
    0 ≤ gate n (i.val+1) ∧ gate n i.val ≤ 1/8 :=
  ⟨(gate_end n) ▸ (gate_anti n).antitone (by omega : i.val+1 ≤ n+1),
   (gate_zero n) ▸ (gate_anti n).antitone (Nat.zero_le _)⟩

theorem center_bounds {n : ℕ} (i : Fin (n+1)) : center i ∈ Ioo 0 (1/8) :=
  ⟨(cell_bounds i).1.trans_lt (center_inner i).1, (center_inner i).2.trans_le (cell_bounds i).2⟩

theorem cell_unique {n : ℕ} {i j : Fin (n+1)} (h : center j ∈ cell i) : j = i := by
  rcases lt_trichotomy j i with h' | h' | h'
  · have hz := (gate_anti n).antitone (show j.val+1 ≤ i.val from h')
    exact (not_le_of_gt (hz.trans_lt (center_inner j).1) h.2).elim
  · exact h'
  · have hz := (gate_anti n).antitone (show i.val+1 ≤ j.val from h')
    exact (not_le_of_gt ((center_inner j).2.trans_le hz) h.1).elim

def power (m : ℕ) := 2*(m+3)
theorem power_even (m : ℕ) : Even (power m) := ⟨m+3,by unfold power; omega⟩
theorem power_pos (m : ℕ) : 0 < power m := by unfold power; omega

def rootProduct (m n : ℕ) (t : ℝ) := ∏ i : Fin (n+1), (t - center i)^power m

def slope (m n : ℕ) (t : ℝ) := ∑ i : Fin (n+1), (power m : ℝ) / (t - center i)

def summit (m n : ℕ) := 1 + (slope m n 1)⁻¹

def background (m n : ℕ) (t : ℝ) := (t-summit m n)*rootProduct m n t/rootProduct m n (summit m n)

variable (m n : ℕ)

theorem root_nonneg (t : ℝ) : 0 ≤ rootProduct m n t :=
  Finset.prod_nonneg fun _ _ => (power_even m).pow_nonneg _

theorem root_pos {t : ℝ} (ht : 1/8 ≤ t) : 0 < rootProduct m n t :=
  Finset.prod_pos fun i _ => pow_pos (sub_pos.mpr ((center_bounds i).2.trans_le ht)) _

theorem slope_pos {t : ℝ} (ht : 1/8 ≤ t) : 0 < slope m n t :=
  Finset.sum_pos (fun i _ => div_pos (Nat.cast_pos.mpr (power_pos m))
    (sub_pos.mpr ((center_bounds i).2.trans_le ht))) Finset.univ_nonempty

theorem slope_anti : AntitoneOn (slope m n) (Ici (1/8)) := by
  intro x hx y hy hxy
  exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (sub_pos.mpr ((center_bounds i).2.trans_le hx)) (sub_le_sub_right hxy _)

theorem summit_bounds : summit m n ∈ Ioo 1 (5/4) := by
  have hlo := slope_pos m n (by norm_num : (1/8:ℝ) ≤ 1)
  have hs : (4:ℝ) < slope m n 1 := by
    let i : Fin (n+1) := 0
    calc
      _ < (power m : ℝ)/(1-center i) := by
        apply (lt_div_iff₀ (by linarith [(center_bounds i).2])).mpr
        have h : 6 ≤ (power m : ℝ) := by exact_mod_cast (show 6 ≤ power m by unfold power; omega)
        linarith [(center_bounds i).1]
      _ ≤ slope m n 1 := Finset.single_le_sum
        (f := fun j : Fin (n+1) => (power m : ℝ)/(1-center j)) (fun j _ => div_nonneg (Nat.cast_nonneg _)
        (by linarith [(center_bounds j).2])) (Finset.mem_univ i)
  have he := (inv_lt_inv₀ hlo (by norm_num : (0:ℝ) < 4)).mpr hs
  unfold summit
  constructor <;> linarith [inv_pos.mpr hlo]

theorem root_summit : 0 < rootProduct m n (summit m n) :=
  root_pos m n (by linarith [(summit_bounds m n).1])

end Wells

end Thirteen.Classic.Tuning
