module

public import Thirteen.OneEven.Slot
public import Thirteen.OneEven.Small

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

variable {m n : ℕ} (i : Site n)

theorem hold_small : Small m (center i) (fun t => hold m i (arg i.1 t)) := by
  have h : ContDiff ℝ 2 (fun t => 1-knot m i (arg i.1 t)) :=
    contDiff_const.sub ((knot_sm m i).comp (arg_sm i.1))
  exact Small.smooth_pow h (by change 1-knot m i (mark i) = 0; simp)

theorem knot_neg_small (j : Site n) : Small m (center i) (fun t => knot m j (-arg i.1 t)) := by
  let f := fun (k : Barrier n) t => shield (scale m n) (mark j) (blocked k) (-arg i.1 t)
  have hf (k : Barrier n) : ContDiff ℝ 2 (f k) :=
    (shield_sm (scale m n) (mark j) (blocked k)).comp (arg_sm i.1).neg
  have he : f (Sum.inl i) (center i) = 0 := by
    apply shield_zero
    intro h
    have h' := blocked_gap j (Sum.inl i)
    rw [h,sub_self,abs_zero] at h'
    norm_num at h'
  have hp := Small.smooth_pow (m := m) (hf _) he
  have h : Small m (center i) (fun t => ∏ k : Barrier n, f k t^flat m) :=
    Small.in_prod Finset.univ (Finset.mem_univ (Sum.inl i)) (fun k => (hf k).continuous.pow (flat m)) hp
  have hc : Continuous (fun t => bell (scale m n) (-arg i.1 t - mark j)) :=
    (bell_smooth (scale m n)).continuous.comp ((arg_sm i.1).continuous.neg.sub continuous_const)
  exact h.mul' hc

theorem hold_neg_small (j : Site n) : Small m (center i) (fun t => 1-hold m j (-arg i.1 t)) := by
  let f := fun t => 1-knot m j (-arg i.1 t)
  have hf : Continuous f := continuous_const.sub ((knot_sm m j).continuous.comp (arg_sm i.1).continuous.neg)
  have he : Small m (center i) (fun t => 1-f t) := by
    simpa only [f,sub_sub_cancel] using knot_neg_small (m := m) i j
  exact he.loss_pow hf (flat m)

theorem wave_small : Small m (center i) (fun t => 1-wave m n (arg i.1 t)) := by
  have h₁ : Small m (center i) (fun t => rest m n (arg i.1 t)) :=
    Small.in_prod Finset.univ (Finset.mem_univ i)
      (fun j => (hold_sm m j).continuous.comp (arg_sm i.1).continuous) (hold_small i)
  have h₂ : Small m (center i) (fun t => 1-rest m n (-arg i.1 t)) :=
    Small.loss_prod Finset.univ (hold_neg_small i)
      (fun j => (hold_sm m j).continuous.comp (arg_sm i.1).continuous.neg)
  convert h₂.add h₁ using 1
  ext t
  unfold wave
  ring

theorem slot_neg_small (j : Site n) : Small m (center i) (fun t => slot m j (-arg i.1 t)) := by
  have hc : Continuous (fun t => spare m j (-arg i.1 t)) :=
    (spare_sm m j).continuous.comp (arg_sm i.1).continuous.neg
  exact ((knot_neg_small i j).mul hc).divc (raw m j (mark j))

theorem slot_side_small {j : Site n} (h : j ≠ i) :
    Small m (center i) (fun t => slot m j (arg i.1 t)) := by
  have h₁ : Small m (center i) (fun t => spare m j (arg i.1 t)) :=
    Small.in_prod (Finset.univ.erase j) (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ i⟩)
      (fun u => (hold_sm m u).continuous.comp (arg_sm i.1).continuous) (hold_small i)
  have hc : Continuous (fun t => knot m j (arg i.1 t)) :=
    (knot_sm m j).continuous.comp (arg_sm i.1).continuous
  exact (h₁.mul' hc).divc (raw m j (mark j))

end Thirteen.Classic.OneEven
