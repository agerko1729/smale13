module

public import Thirteen.Clique.Size
public import Thirteen.Boson.Recurrence
public import Thirteen.Recurse.Data

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


/-- Cost k measures the logarithm of the maximum multiplicative number
of summands along a path. Order a pays for the bracket operations. -/
inductive Formula (Z : ℝ → Prop) : ℕ → ℕ → (ℝ → ℝ) → Prop where
  | leaf {k : ℕ} {f : ℝ → ℝ} (h : Recurse.Computed Z 0 (2^k) f) : Formula Z 1 k f
  | sum {U : Type} [Fintype U] {k e a : ℕ} (f : U → ℝ → ℝ)
      (ha : 0 < a) (h : ∀ i, Formula Z a k (f i)) (he : Fintype.card U ≤ 2^e) :
      Formula Z a (k+e) (fun x => ∑ i, f i x)
  | prod {U : Type} [Fintype U] {k a : ℕ} (f : U → ℝ → ℝ)
      (ha : 0 < a) (h : ∀ i, Formula Z a k (f i)) :
      Formula Z ((Fintype.card U+1)*a) k (fun x => ∏ i, f i x)
  | scale {k a : ℕ} {f : ℝ → ℝ} (h : Formula Z a k f) (c : ℝ) :
      Formula Z a k (fun x => c * f x)
  | mono {k l a : ℕ} {f : ℝ → ℝ} (h : Formula Z a k f) (hl : k ≤ l) : Formula Z a l f

variable {I E A B : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Boson (cost K)
variable {w : Weights I E} {T : Tables w} {W H k a : ℕ} {Z : ℝ → Prop}

def Good (Z : ℝ → Prop) (w : Weights I E) (T : Tables w) (a k : ℕ) : Prop :=
  ∀ i x, Formula Z a k (T i x)

theorem formula_simple (ha : 0 < a) (h : Good Z w T a k) (hw : energy w ≤ W) :
    Formula Z ((Fintype.card I+1)*a) (k+cost W H 0 (mass I E)) (value w T) := by
  have he := profile_card hw
  unfold value
  refine Formula.sum _ (by positivity) (fun x => ?_) (he.trans (Nat.pow_le_pow_right (by decide) ?_))
  · let c : ℝ := ∏ i, ∏ j, ∏ e, if (x i).1 j e = (x j).2 i e then 1 else 0
    have hp := Formula.prod (fun i => T i (x i)) ha (fun i => h i (x i))
    convert hp.scale c using 1
    funext t
    exact mul_comm _ _
  · unfold cost
    omega

def localCost (W M g : ℕ) : ℕ := 12*(M + Nat.sqrt (M/g*W))

omit [DecidableEq B] in
theorem formula_merge (F : Frame w A B) (ha : 0 < a) (h : Good Z w T a k)
    (hw : energy w ≤ W) (b : Aux F.next) :
    Good Z F.next (F.entries T b) ((Fintype.card A+1)*a)
      (k + localCost W (mass I E) (Fintype.card A)) := by
  intro i u
  have hc := group_card F.vert i hw
  dsimp only at hc
  unfold Frame.entries merge
  refine Formula.sum _ (by positivity) (fun x => ?_) (hc.trans (Nat.pow_le_pow_right (by decide) ?_))
  · exact (Formula.prod (fun j => T (F.vert (i,j)) (x j)) ha (fun j => h _ (x j))).scale _
  · unfold localCost
    have := Nat.div_le_self (mass I E) (Fintype.card A)
    omega

/-- Bracket depth multiplier after j merges and the final two-vertex product. -/
def order (j : ℕ) := 3*(K j-1)

theorem order_pos (j : ℕ) : 0 < order j := by
  have := Boson.K_ge j
  unfold order
  omega

theorem order_succ (j : ℕ) : order (j+1) = order j * (K j+1) := by
  have hg := Boson.K_ge j
  have h := Nat.sub_add_cancel (by omega : 1 ≤ K j)
  unfold order
  rw [Boson.K_succ, mul_assoc]
  congr 1
  have ht := Nat.sub_add_cancel (by nlinarith : 1 ≤ K j * K j)
  nlinarith

def Available : Prop := ∀ m n : ℕ, Nonempty (Cross.Crossing m n)

theorem contract (hc : Available) (hw : 2*(W+1) ≤ 2^H) (j : ℕ)
    (hn : Fintype.card I = K j) (he : Even (Fintype.card E))
    (hb : energy w ≤ W) (ha : 0 < a) (hT : Good Z w T a k) :
    Formula Z (order j*a) (k+cost W H j (mass I E)) (value w T) := by
  induction j generalizing I E a k with
  | zero =>
    have h := formula_simple (H := H) ha hT hb
    rw [hn] at h
    exact h
  | succ j ih =>
    let A := Fin (K j)
    obtain ⟨b,hb'⟩ := he
    let B := Fin b
    let v : A × A ≃ I := Fintype.equivOfCardEq (by simp [A,hn,Boson.K_succ])
    let c : B × Bool ≃ E := Fintype.equivOfCardEq (by simp [B,hb',mul_two])
    let D : Paint v c w := fun _ => (hc _ _).some
    let M := mass I E
    let G := localCost W M (K j)
    have hm : mass A (Lane A B) = M/2 := by
      have hw' := half_mass v c
      unfold M
      omega
    have hs : Even (Fintype.card (Lane A B)) := by
      simp only [Lane,A,Fintype.card_prod,Fintype.card_fin]
      exact ((Boson.K_even j).mul_right _).mul_right _
    have ha' : 0 < order (j+1)*a := Nat.mul_pos (order_pos _) ha
    have terms (s : Pieces D) (p : Aux (take D s).next) :
        Formula Z (order (j+1)*a) (k+G+cost W H j (M/2))
          (value (take D s).next ((take D s).entries T p)) := by
      have hh := formula_merge (take D s) ha hT hb p
      rw [show Fintype.card A = K j from Fintype.card_fin _] at hh
      have ht := ih (Fintype.card_fin _) hs ((conserve D s).trans hb) (by positivity) hh
      rw [hm, ←mul_assoc, ←order_succ] at ht
      exact ht
    have inner (s : Pieces D) :
        Formula Z (order (j+1)*a) (k+G+cost W H j (M/2)+2*H*M)
          (fun x => ∑ p : Aux (take D s).next, value (take D s).next ((take D s).entries T p) x) := by
      apply Formula.sum _ ha' (terms s)
      have he' := (conserve D s).trans hb
      refine (aux_card (H := H) (w := (take D s).next) (by omega)).trans ?_
      rw [hm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    have hz := Formula.sum _ ha' inner (pieces_card D (H := H) (by omega))
    rw [←reduce D] at hz
    apply hz.mono
    change k+G+cost W H j (M/2)+2*H*M+4*H*M ≤ k+cost W H (j+1) M
    unfold G localCost
    rw [cost]
    nlinarith only []

end Thirteen.Clique
