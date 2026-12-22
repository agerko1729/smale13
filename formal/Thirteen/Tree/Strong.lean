module

public import Thirteen.Recurse.Data
public import Thirteen.Sums.Assembly
public import Thirteen.Word.Algebra

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

open Recurse

variable {Z : ℝ → Prop} {r L : ℕ} {f : ℝ → ℝ}

theorem cost_pos (hf : Computed Z r L f) : 0 < L := by
  induction hf with
  | leaf => exact Fintype.card_pos
  | @node U _ _ r L f h ih =>
    exact Nat.mul_pos Fintype.card_pos (ih (Classical.arbitrary U) 0)
  | scale h c ih => exact ih
  | mono h hle ih => exact ih.trans_le hle

theorem word_scale (hf : Word.Strong L f) (c : ℝ) : Word.Strong L (fun x => c * f x) := by
  refine ⟨hf.diff.const_mul _,fun z a => ?_⟩
  convert hf.weighted (z*c) a using 1
  funext x
  unfold Word.timesExp
  ring

theorem word (hf : Computed Z r L f) : Word.Strong (3*8^(64*r)*L) f := by
  induction hf with
  | leaf c b _ =>
    simpa using Word.strong_sum Finset.univ (fun i => Word.strong_atom (c i) (b i))
  | @node U _ _ r L f h ih =>
    have hl := cost_pos (h (Classical.arbitrary U) 0)
    have hL : 3 ≤ 3*8^(64*r)*L :=
      (Nat.le_mul_of_pos_right 3 (by positivity)).trans (Nat.le_mul_of_pos_right _ hl)
    have hs := Word.strong_sum Finset.univ (fun i => Word.strong_prod Finset.univ hL (ih i))
    simp only [Finset.card_univ,Fintype.card_fin] at hs
    rw [mul_add,mul_one,pow_add]
    convert hs using 1
    ac_rfl
  | scale h c ih => exact word_scale ih c
  | mono h hle ih => exact ih.mono (Nat.mul_le_mul_left _ hle)

/-- The common bracket depth and a length factor for the analytic words. -/
def depth (h r : ℕ) : ℕ := 65^r*Sums.Denoms.depth h
def cost (h r : ℕ) : ℕ := 2^(10*depth h r)
def bias (a : ℝ) (r : ℕ) : ℝ := 65^r*a

theorem depth_pos (h r : ℕ) : 0 < depth h r := by
  unfold depth Sums.Denoms.depth
  positivity

theorem depth_succ (h r : ℕ) : depth h (r+1) = 65*depth h r := by
  unfold depth
  rw [pow_succ',mul_assoc]

theorem bias_succ (a : ℝ) (r : ℕ) : bias a (r+1) = 65*bias a r := by
  unfold bias
  rw [pow_succ',mul_assoc]

theorem cost_start (h : ℕ) : 16^(Sums.Denoms.depth h) ≤ cost h 0 := by
  unfold cost depth
  rw [pow_zero,one_mul,show 16 = (2:ℕ)^4 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_step (h r : ℕ) :
    cost h r*(4*2^(2*depth h r+1))^64 ≤ cost h (r+1) := by
  have hr := depth_pos h r
  unfold cost
  rw [depth_succ,show 4 = (2:ℕ)^2 by decide,← pow_add,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {h Q : ℕ} (D : Sums.Denoms h) (hQ : 4 ≤ Q) (hq : ∀ i, 2*D.p i ≤ Q)

theorem sum_scale {a : ℝ} (hf : Sums.Strong Q r L a f) (c : ℝ) :
    Sums.Strong Q r L a (fun x => c * f x) := by
  refine ⟨hf.diff.const_mul _,fun i hi => ?_⟩
  convert (hf.weighted i hi).scale c using 1
  funext x
  unfold Sums.shift
  ring

theorem strong_prod {a : ℝ} {f : Fin 64 → ℝ → ℝ}
    (h₁ : Sums.Strong Q (depth h r) (cost h r*L) (bias a r) (fun _ => 1))
    (hf : ∀ i, Sums.Strong Q (depth h r) (cost h r*L) (bias a r) (f i)) :
    Sums.Strong Q (depth h (r+1)) (cost h (r+1)*L) (bias a (r+1)) (fun x => ∏ i, f i x) := by
  have hg := Sums.Strong.prod Finset.univ h₁ hf
  rw [Finset.card_fin] at hg
  rw [depth_succ,bias_succ]
  have ht := Nat.mul_le_mul_right L (cost_step h r)
  rw [mul_right_comm] at ht
  simpa only [Nat.cast_ofNat,show (64:ℝ)+1 = 65 by norm_num] using hg.mono ht

include hQ hq in
theorem one (r : ℕ) : Sums.Strong Q (depth h r) (cost h r) (bias D.bias r) (fun _ => 1) := by
  induction r with
  | zero =>
    simpa [depth,bias,Sums.mode] using (D.strong_atom hQ hq 1 0 D.positive).mono (cost_start h)
  | succ r ih =>
    have h₁ : Sums.Strong Q (depth h r) (cost h r*1) (bias D.bias r) (fun _ => 1) := by simpa using ih
    simpa only [mul_one,Finset.prod_const_one] using strong_prod h₁ (fun _ => h₁)

include hQ hq in
theorem classical (hf : Computed Z r L f) {z : ℝ} (hz : 0 < z)
    (hZ : ∀ b, Z b → ∃ u : ℕ, u < D.M ∧ b = z*u) :
    Sums.Strong Q (depth h r) (cost h r * L) (bias D.bias r)
      (fun s => f (s/(z*D.M))) := by
  induction hf with
  | @leaf U _ _ c b hb =>
    have hg (i : U) : Sums.Strong Q (depth h 0) (cost h 0) (bias D.bias 0)
        (fun x => c i * Real.exp (b i * (x/(z*D.M)))) := by
      obtain ⟨u,hu,he⟩ := hZ _ (hb i)
      have hm := D.positive
      have key (x : ℝ) : b i*(x/(z*D.M)) = (u:ℝ)/D.M*x := by rw [he]; field_simp
      simpa [key,depth,bias,Sums.mode] using (D.strong_atom hQ hq (c i) u hu).mono (cost_start h)
    simpa only [Finset.card_univ] using Sums.strong_sum Finset.univ (depth_pos h 0) hg
  | @node U _ _ r L f h' ih =>
    have hl := cost_pos (h' (Classical.arbitrary U) 0)
    have h₁ := (one D hQ hq r).mono (Nat.le_mul_of_pos_right (cost h r) hl)
    have h₂ := Sums.strong_sum Finset.univ (depth_pos h (r+1)) (fun i => strong_prod h₁ (ih i))
    rw [Finset.card_univ,show cost h (r+1)*L*Fintype.card U = cost h (r+1)*(Fintype.card U*L)
      by ac_rfl] at h₂
    exact h₂
  | scale h' c ih => exact sum_scale ih c
  | mono h' hle ih => exact ih.mono (Nat.mul_le_mul_left _ hle)

end Thirteen.Tree
