module

public import Thirteen.Sums.Built
public import Thirteen.Sums.Digits
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

variable {Q r s L M : ℕ} {a b : ℝ}

theorem mode_deriv (a x : ℝ) : HasDerivAt (mode a) (a*mode a x) x := by
  unfold mode
  simpa [mul_comm] using (((hasDerivAt_id' x).const_mul a).exp)

theorem lie_modes (a b : ℝ) :
    lie (mode a) (mode b) = fun x => (b-a)*mode (a+b) x := by
  funext x
  unfold lie
  rw [(mode_deriv a x).deriv,(mode_deriv b x).deriv]
  simp only [mode, add_mul, Real.exp_add]
  ring

theorem Built.join (hf : Built Q r L (mode a)) (hg : Built Q s M (mode b))
    (h : s ≤ r) (hne : a ≠ b) :
    Built Q (r+s) (2^(2*s+1)*(L+M)) (mode (a+b)) := by
  have hu := (hf.bracket hg h).scale (b-a)⁻¹
  rw [lie_modes] at hu
  simpa only [← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),one_mul] using hu

theorem Built.leaf (hf : Built Q r (16^r) (mode a)) (hg : Built Q 1 1 (mode b))
    (hr : 0 < r) (hne : a ≠ b) : Built Q (r+1) (16^(r+1)) (mode (a+b)) := by
  refine (hf.join hg hr hne).mono ?_
  rw [pow_succ 16]
  have hp : 0 < 16^r := by positivity
  omega

/-- A starting pair avoids coincidences when bracketing all remaining modes. -/
theorem starter (hQ : 4 ≤ Q) : Built Q 2 (16^2) (mode (-5)) := by
  have hp := Built.atom (Q := Q) (j := 1) (q := 4) (by decide) (by decide) (by decide) hQ
  have hq := Built.atom (Q := Q) (j := 3) (q := 4) (by decide) (by decide) (by decide) hQ
  have hk := (hp.mono (by decide : 1 ≤ 16^1)).leaf hq (by decide) (by norm_num)
  norm_num at hk ⊢
  exact hk

/-- A list of labels in the atom range never collides with the sum to date. -/
theorem accumulator {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, -3 ≤ a i ∧ a i ≤ 0 ∧ Built Q 1 1 (mode (a i)))
    {u : ℝ} (hu : u < -3) (hr : 0 < r) (hf : Built Q r (16^r) (mode u)) :
    u + ∑ i ∈ s, a i < -3 ∧
    Built Q (r+s.card) (16^(r+s.card)) (mode (u + ∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hu hf
  | @insert j s hj ih =>
    obtain ⟨hl,hh,hg⟩ := ha j (Finset.mem_insert_self _ _)
    obtain ⟨hlt,hb⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, ← Nat.add_assoc]
    rw [show u+(a j+∑ i ∈ s, a i) = (u+∑ i ∈ s, a i)+a j by ring]
    exact ⟨by linarith, hb.leaf hg (by omega) (hlt.trans_le hl).ne⟩


theorem repeat_mode (n : ℕ) (ha : -3 ≤ a) (ha' : a ≤ 0) (hg : Built Q 1 1 (mode a))
    {u : ℝ} (hu : u < -3) (hr : 0 < r) (hf : Built Q r (16^r) (mode u)) :
    u + n * a < -3 ∧ Built Q (r+n) (16^(r+n)) (mode (u+n*a)) := by
  simpa using accumulator (Finset.univ : Finset (Fin n)) (fun _ => a)
    (fun _ _ => ⟨ha,ha',hg⟩) hu hr hf

namespace Denoms
variable {h : ℕ} (D : Denoms h)

def bias : ℝ := -5 + ∑ i, (-3 + 1/(2*(D.p i : ℝ))) - 11/2*(h+2) + h+1
def depth (h : ℕ) := 3*h+6

/-- Add all Chinese remainder digits and correct the integer offset by pairs
of low-degree contacts. We keep three possible shifts for polarization. -/
theorem synth (hQ : 4 ≤ Q) (hq : ∀ i, 2 * D.p i ≤ Q)
    (a : ℕ) (ha : a < D.M) (ν : ℕ) (hν : ν ≤ 2) :
    Built Q (depth h) (16^(depth h)) (mode (D.bias + (ν-1 : ℝ) + (a : ℝ)/D.M)) := by
  obtain ⟨x,H,hl,hx⟩ := D.digits a ha
  let f := fun i => -3 + (↑(2*(x i).val+1) : ℝ) / (↑(2*D.p i) : ℝ)
  have ht (i : Fin h) : -3 ≤ f i ∧ f i ≤ 0 ∧ Built Q 1 1 (mode (f i)) := by
    have hp := D.pos i
    have hd : 2*(x i).val+1 < 2*D.p i := by have := (x i).isLt; omega
    have ht : 0 ≤ (↑(2*(x i).val+1) : ℝ) / (↑(2*D.p i) : ℝ) := by positivity
    have ht' : (↑(2*(x i).val+1) : ℝ) / (↑(2*D.p i) : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hd)
    refine ⟨by unfold f; linarith,by unfold f; linarith,
      Built.atom (by exact ⟨D.p i,by omega⟩) ⟨(x i).val,rfl⟩ hd (hq i)⟩
  have hv (i : Fin h) : f i = (-3 + 1/(2*(D.p i : ℝ))) + ((x i).val : ℝ)/D.p i := by
    unfold f
    have hp := D.pos i
    push_cast
    field_simp
    ring
  have he : ∑ i, f i = (∑ i, (-3+1/(2*(D.p i : ℝ)))) + ((a : ℝ)/D.M + H) := by
    simp_rw [hv]
    rw [Finset.sum_add_distrib,hx]
  have hd := accumulator Finset.univ f (fun i _ => ht i)
    (by norm_num : (-5 : ℝ) < -3) (by decide : 0 < 2) (starter hQ)
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  let N := h-H+ν
  have hN : N ≤ h+2 := by unfold N; omega
  have h₁ : Built Q 1 1 (mode (-9/4)) := by
    have h' := Built.atom (j := 3) (q := 4) (by decide) (by decide) (by decide) hQ
    norm_num at h' ⊢
    exact h'
  have h₂ : Built Q 1 1 (mode (-11/4)) := by
    have h' := Built.atom (j := 1) (q := 4) (by decide) (by decide) (by decide) hQ
    norm_num at h' ⊢
    exact h'
  have hf := repeat_mode (2*N) (by norm_num) (by norm_num) h₁ hd.1 (by omega) hd.2
  have hg := (repeat_mode (2*(h+2-N)) (by norm_num) (by norm_num) h₂ hf.1 (by omega) hf.2).2
  have hn : 2+h+2*N+2*(h+2-N) = depth h := by unfold depth; omega
  rw [hn,he] at hg
  convert hg using 2
  unfold bias
  push_cast [Nat.cast_sub hN]
  dsimp only [N]
  push_cast [Nat.cast_sub hl]
  ring

end Denoms

end Thirteen.Sums
