module

public import Thirteen.Clique.Rules
public import Thirteen.Tree.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {Z : ℝ → Prop} {a k : ℕ} {f : ℝ → ℝ}

theorem Formula.widen {Y : ℝ → Prop} (hf : Formula Z a k f) (hz : ∀ b, Z b → Y b) :
    Formula Y a k f := by
  induction hf with
  | leaf h => exact .leaf (Tree.computed_mono h hz)
  | sum f ha _ he ih => exact .sum f ha ih he
  | prod f ha _ ih => exact .prod f ha ih
  | scale h c ih => exact .scale ih c
  | mono h hl ih => exact .mono ih hl

def length (a k : ℕ) := 2^(10*a+k)

theorem add_length (a k t : ℕ) : length a (k+t) = length a k * 2^t := by
  unfold length
  rw [←add_assoc,pow_add]

theorem length_mono {a k l : ℕ} (h : k ≤ l) : length a k ≤ length a l :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h _)

theorem length_prod (n k : ℕ) {a : ℕ} (ha : 0 < a) :
    length a k * (4*2^(2*a+1))^n ≤ length ((n+1)*a) k := by
  unfold length
  rw [show 4 = (2:ℕ)^2 by decide,←pow_add,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem Formula.planar (hf : Formula Z a k f) : Word.Strong (length a k) f := by
  induction hf with
  | leaf h =>
    apply (Tree.word h).mono
    unfold length
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by norm_num)
  | @sum U _ k e a f ha h he ih =>
    have hh := Word.strong_sum Finset.univ ih
    rw [Finset.card_univ] at hh
    rw [add_length]
    exact hh.mono (Nat.mul_le_mul_left _ he)
  | @prod U _ k a f ha h ih =>
    have hl : 3 ≤ length a k := by
      apply le_trans (by decide : 3 ≤ 2^2)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Word.strong_prod Finset.univ hl ih
    rw [Finset.card_univ] at hh
    apply hh.mono
    refine le_trans ?_ (length_prod _ _ ha)
    have hp : 2 ≤ 2^(2*a+1) := Nat.le_self_pow (by omega) _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  | scale h c ih => exact Tree.word_scale ih c
  | mono h hl ih => exact ih.mono (length_mono hl)

section
variable {h Q : ℕ} (D : Sums.Denoms h) (hQ : 4 ≤ Q) (hq : ∀ i, 2*D.p i ≤ Q)

abbrev depth (h a : ℕ) := a * Sums.Denoms.depth h
def bias (c : ℝ) (a : ℕ) := a*c

theorem depth_pos (h : ℕ) (ha : 0 < a) : 0 < depth h a := by
  unfold depth Sums.Denoms.depth
  positivity

theorem multiply {U : Type} [Fintype U] (ha : 0 < a) (c : ℝ) (g : U → ℝ → ℝ)
    (he : Sums.Strong Q (depth h a) (length (depth h a) k) (bias c a) (fun _ => 1))
    (hg : ∀ i, Sums.Strong Q (depth h a) (length (depth h a) k) (bias c a) (g i)) :
    let b := (Fintype.card U+1)*a
    Sums.Strong Q (depth h b) (length (depth h b) k) (bias c b) (fun x => ∏ i, g i x) := by
  have hp := Sums.Strong.prod Finset.univ he hg
  rw [Finset.card_univ] at hp
  have ht := length_prod (Fintype.card U) k (depth_pos h ha)
  simpa only [depth,bias,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc] using hp.mono ht

include hQ hq in
theorem one (ha : 0 < a) :
    Sums.Strong Q (depth h a) (length (depth h a) k) (bias D.bias a) (fun _ => 1) := by
  have ht := (Tree.one D hQ hq 0).mono (show Tree.cost h 0 ≤ length (depth h 1) k by
    unfold Tree.cost Tree.depth depth length
    simp only [pow_zero,one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hu : Sums.Strong Q (depth h 1) (length (depth h 1) k) (bias D.bias 1) (fun _ => 1) := by
    simpa only [Tree.depth,Tree.bias,depth,bias,Nat.cast_one,one_mul,pow_zero] using ht
  have hv := multiply (by decide : 0 < 1) D.bias (fun _ : Fin (a-1) => fun _ => 1) hu (fun _ => hu)
  simpa only [Nat.sub_add_cancel ha,mul_one,Fintype.card_fin, Finset.prod_const_one] using hv

include hQ hq in
theorem Formula.classical (hf : Formula Z a k f) {z : ℝ} (hz : 0 < z)
    (hZ : ∀ b, Z b → ∃ u : ℕ, u < D.M ∧ b = z*u) :
    Sums.Strong Q (depth h a) (length (depth h a) k) (bias D.bias a)
      (fun s => f (s/(z*D.M))) := by
  induction hf with
  | leaf h' =>
    simpa only [Tree.depth,Tree.cost,Tree.bias,depth,bias,Nat.cast_one,one_mul,pow_zero,length,pow_add]
      using Tree.classical D hQ hq h' hz hZ
  | @sum U _ k e a f ha h' he ih =>
    have hh := Sums.strong_sum Finset.univ (depth_pos h ha) ih
    rw [Finset.card_univ] at hh
    rw [add_length]
    exact hh.mono (Nat.mul_le_mul_left _ he)
  | prod f ha h' ih => exact multiply ha D.bias _ (one D hQ hq ha) ih
  | scale h' c ih => exact Tree.sum_scale ih c
  | mono h' hl ih => exact ih.mono (length_mono hl)
end

end Thirteen.Clique
