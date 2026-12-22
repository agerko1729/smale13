module

public import Thirteen.Sums.Modes
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

def shift (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := mode a x * f x

structure Strong (Q r L : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  weighted : ∀ i : ℝ, i = -1 ∨ i = 0 ∨ i = 1 → Built Q r L (shift (a+i) f)

variable {Q r s L M : ℕ} {a b : ℝ} {f g : ℝ → ℝ}

theorem lie_shift (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b x : ℝ) :
    lie (shift a f) (shift b g) x =
      mode (a+b) x * (lie f g x + (b-a)*f x*g x) := by
  have hd (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a : ℝ) :
      deriv (shift a f) x = a*mode a x*f x + mode a x * deriv f x :=
    ((mode_deriv a x).fun_mul (hf x).hasDerivAt).deriv
  unfold lie
  rw [hd _ hf, hd _ hg]
  simp only [shift, mode, add_mul, Real.exp_add]
  ring

theorem Strong.mono (hf : Strong Q r L a f) (hle : L ≤ M) : Strong Q r M a f :=
  ⟨hf.diff, fun _ hi => (hf.weighted _ hi).mono hle⟩

theorem Strong.add (hf : Strong Q r L a f) (hg : Strong Q r M a g) :
    Strong Q r (L+M) a (fun x => f x + g x) := by
  refine ⟨hf.diff.add hg.diff, fun i hi => ?_⟩
  have he : shift (a+i) (fun x => f x + g x) =
      fun x => shift (a+i) f x + shift (a+i) g x := by funext x; exact mul_add ..
  rw [he]
  exact (hf.weighted _ hi).add (hg.weighted _ hi)

theorem strong_sum {ι : Type} (T : Finset ι) {F : ι → ℝ → ℝ}
    (hr : 0 < r) (h : ∀ i, Strong Q r L a (F i)) :
    Strong Q r (L*T.card) a (fun x => ∑ i ∈ T, F i x) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,Finset.sum_empty]
    refine ⟨differentiable_const _, fun i _ => ?_⟩
    have he : shift (a+i) (fun _ => 0) = fun _ => 0 := by funext x; simp [shift]
    rw [he]
    exact Built.zero hr
  | @insert j T hj ih =>
    simp only [Finset.card_insert_of_notMem hj,Finset.sum_insert hj]
    exact ((h j).add ih).mono (by rw [mul_add,mul_one]; omega)

theorem Strong.mul (hf : Strong Q r L a f) (hg : Strong Q s M b g) (hle : s ≤ r) :
    Strong Q (r+s) (2*2^(2*s+1)*(L+M)) (a+b) (fun x => f x * g x) := by
  refine ⟨hf.diff.mul hg.diff, fun v hv => ?_⟩
  have hex : ∃ i j : ℝ, (i = -1 ∨ i = 0 ∨ i = 1) ∧ (j = -1 ∨ j = 0 ∨ j = 1) ∧
      i ≠ j ∧ i+j = v := by
    rcases hv with rfl|rfl|rfl
    · exact ⟨-1,0,by norm_num⟩
    · exact ⟨-1,1,by norm_num⟩
    · exact ⟨0,1,by norm_num⟩
  obtain ⟨i,j,hi,hj,hn,he⟩ := hex
  have h₁ := (hf.weighted i hi).bracket (hg.weighted j hj) hle
  have h₂ := (hf.weighted j hj).bracket (hg.weighted i hi) hle
  have eqn : shift (a+b+v) (fun x => f x*g x) = fun x =>
      (2*(j-i))⁻¹ * (lie (shift (a+i) f) (shift (b+j) g) x +
        -1 * lie (shift (a+j) f) (shift (b+i) g) x) := by
    funext x
    rw [lie_shift hf.diff hg.diff,lie_shift hf.diff hg.diff,
      show a+i+(b+j) = a+b+v by linarith, show a+j+(b+i) = a+b+v by linarith]
    have hji : j-i ≠ 0 := sub_ne_zero.mpr hn.symm
    unfold shift
    field_simp
    ring
  rw [eqn,show 2*2^(2*s+1)*(L+M) = 2^(2*s+1)*(L+M)+2^(2*s+1)*(L+M) by ring]
  exact (h₁.add (h₂.scale (-1))).scale _


theorem Strong.prod {ι : Type} (T : Finset ι) {F : ι → ℝ → ℝ}
    (h₁ : Strong Q r L a (fun _ => 1)) (h : ∀ i, Strong Q r L a (F i)) :
    Strong Q ((T.card+1)*r) (L*(4*2^(2*r+1))^T.card) ((T.card+1)*a)
      (fun x => ∏ i ∈ T, F i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h₁
  | @insert j T hj ih =>
    have hn : r ≤ (T.card+1)*r := Nat.le_mul_of_pos_left _ (by omega)
    have hm := ih.mul (h j) hn
    have hu : L ≤ L*(4*2^(2*r+1))^T.card := Nat.le_mul_of_pos_right _ (by positivity)
    have hl : 2*2^(2*r+1)*(L*(4*2^(2*r+1))^T.card + L) ≤ L*(4*2^(2*r+1))^(T.card+1) := by
      calc
        _ ≤ 2*2^(2*r+1)*(L*(4*2^(2*r+1))^T.card + L*(4*2^(2*r+1))^T.card) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
        _ = _ := by rw [pow_succ (4*_)]; ring
    rw [Finset.card_insert_of_notMem hj]
    have he : (fun x => ∏ i ∈ insert j T, F i x) = fun x => (∏ i ∈ T, F i x)*F j x := by
      funext x
      rw [Finset.prod_insert hj,mul_comm]
    rw [he]
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hm.mono hl

namespace Denoms
variable {h : ℕ} (D : Denoms h) {k m t : ℕ}

theorem strong_atom (hQ : 4 ≤ Q) (hq : ∀ i, 2 * D.p i ≤ Q)
    (c : ℝ) (u : ℕ) (hu : u < D.M) :
    Strong Q (depth h) (16^(depth h)) D.bias (fun x => c * mode ((u : ℝ)/D.M) x) := by
  refine ⟨fun x => ((mode_deriv _ x).const_mul c).differentiableAt, ?_⟩
  intro i hi
  have hex : ∃ v : ℕ, v ≤ 2 ∧ i = (v:ℝ)-1 := by
    rcases hi with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
  obtain ⟨v,hv,rfl⟩ := hex
  have ha := (D.synth hQ hq u hu v hv).scale c
  convert ha using 1
  funext x
  simp only [shift,mode,add_mul,Real.exp_add]
  ring

def cost (h m : ℕ) := 16^(depth h)*(4*2^(2*depth h+1))^m

theorem strong_SPS (hQ : 4 ≤ Q) (hq : ∀ i, 2 * D.p i ≤ Q) (ht : 0 < t)
    (c : Fin k → Fin m → Fin t → ℝ) (u : Fin k → Fin m → Fin t → ℕ)
    (hu : ∀ i j l, u i j l < D.M) :
    Built Q ((m+1)*depth h) (cost h m*(k*t))
      (shift ((m+1)*D.bias) (SPS k m t c (fun i j l => (u i j l : ℝ)/D.M))) := by
  let d := depth h
  let W := 16^d*t
  let F := fun i j x => ∑ l, c i j l * mode ((u i j l : ℝ)/D.M) x
  have hd : 0 < d := by unfold d depth; omega
  have hf (i : Fin k) (j : Fin m) : Strong Q d W D.bias (F i j) := by
    simpa only [Finset.card_fin] using strong_sum Finset.univ hd
      (fun l => D.strong_atom hQ hq (c i j l) _ (hu i j l))
  have he : Strong Q d W D.bias (fun _ => 1) := by
    have hl : 16^d ≤ W := Nat.le_mul_of_pos_right _ ht
    simpa [mode] using (D.strong_atom hQ hq 1 0 D.positive).mono hl
  have hg (i : Fin k) :
      Strong Q ((m+1)*d) (W*(4*2^(2*d+1))^m) ((m+1)*D.bias) (fun x => ∏ j, F i j x) := by
    simpa only [Finset.card_fin] using Strong.prod Finset.univ he (hf i)
  have H := (strong_sum Finset.univ (by positivity : 0 < (m+1)*d) hg).weighted 0 (by simp)
  rw [add_zero,Finset.card_fin, show W*(4*2^(2*d+1))^m*k = cost h m*(k*t) by
    unfold cost W d; ring] at H
  exact H

end Denoms

end Thirteen.Sums
