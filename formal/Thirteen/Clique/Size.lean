module

public import Thirteen.Clique.Choose
public import Thirteen.Boson.Bounds

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


variable {I E A B : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The number of directed channels, including loops. -/
def mass (I E : Type) [Fintype I] [Fintype E] : ℕ :=
  Fintype.card I * Fintype.card I * Fintype.card E

variable {v : A × A ≃ I} {ch : B × Bool ≃ E} {w : Weights I E} (D : Paint v ch w)

omit [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq B] in
theorem half_mass (v : A × A ≃ I) (ch : B × Bool ≃ E) :
    2 * mass A (Lane A B) = mass I E := by
  unfold mass Lane
  rw [← Fintype.card_congr v, ← Fintype.card_congr ch]
  simp only [Fintype.card_prod, Fintype.card_bool]
  ac_rfl

omit [DecidableEq I] [DecidableEq E] in
theorem bounded (i j : I) (p : E) : w i j p ≤ energy w := by
  unfold energy
  calc
    _ ≤ ∑ a, w i j a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    _ ≤ ∑ b, ∑ a, w i b a := Finset.single_le_sum (f := fun b => ∑ a, w i b a)
       (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, ∑ k, w a b k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit [DecidableEq I] [DecidableEq E] in
theorem pieces_card {H : ℕ} (h : 2*(energy w+1) ≤ 2^H) :
    Fintype.card (Pieces D) ≤ 2^(4*H*mass I E) := by
  have he (q : Rect A B) : primary v ch w q + secondary v ch w q ≤ energy w := by
    rw [energy, sum_grid v ch]
    exact Finset.single_le_sum (f := fun t => primary v ch w t + secondary v ch w t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hd (q : Rect A B) : (D q).card ≤ 2^(4*H) := by
    rw [mul_comm, pow_mul]
    exact (D q).small.trans (Nat.pow_le_pow_left (by have := he q; omega) _)
  have hn : Fintype.card (Rect A B) ≤ mass I E := by
    have hx := half_mass v ch
    change Fintype.card ((A×A) × Lane A B) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod]
    change mass A (Lane A B) ≤ _
    omega
  simp only [Pieces, Fintype.card_pi, Fintype.card_fin]
  calc
    _ ≤ ∏ _ : Rect A B, 2^(4*H) := Finset.prod_le_prod (fun q _ => hd q)
    _ = 2^(4*H*Fintype.card (Rect A B)) := by simp [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)

theorem aux_card {H : ℕ} (h : 2*(energy w+1) ≤ 2^H) :
    Fintype.card (Aux w) ≤ 2^(2*H*mass I E) := by
  simp only [Aux, Fintype.card_pi, Fintype.card_fin]
  calc
    _ ≤ ∏ _ : I, ∏ _ : I, ∏ _ : E, (2^H)^2 := by
      refine Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ =>
        Finset.prod_le_prod fun e _ => Nat.pow_le_pow_left ?_ 2
      have := bounded (w := w) i j e
      omega
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, ←pow_mul, mass]
      congr 1
      ac_rfl

section
variable {C : Type} [Fintype C] [DecidableEq C]

theorem endpoints_card (w : C → I → E → ℕ) {u W : ℕ}
    (hu : Fintype.card C * Fintype.card I * Fintype.card E ≤ u)
    (hw : (∑ i, ∑ j, ∑ e, w i j e) ≤ W) :
    (∏ i, ∏ j, ∏ e, Fintype.card (Nat.Partition (w i j e))) ≤
      2^(6*(u + Nat.sqrt (u*W))) := by
  let f : C × I × E → ℕ := fun a => w a.1 a.2.1 a.2.2
  have hh := Boson.product_card f
  rw [Fintype.card_pi] at hh
  simp only [f,Fintype.card_prod,Fintype.sum_prod_type,Fintype.prod_prod_type,←mul_assoc] at hh
  apply hh.trans
  gcongr

theorem states_card (g : C → I) {u W : ℕ}
    (hu : Fintype.card C * Fintype.card I * Fintype.card E ≤ u)
    (hin : (∑ i, ∑ j, ∑ e, w (g i) j e) ≤ W)
    (hout : (∑ i, ∑ j, ∑ e, w j (g i) e) ≤ W) :
    Fintype.card ((i : C) → States w (g i)) ≤ 2^(12*(u + Nat.sqrt (u*W))) := by
  have a := endpoints_card (fun i j e => w (g i) j e) hu hin
  have b := endpoints_card (fun i j e => w j (g i) e) hu hout
  rw [Fintype.card_pi]
  simp only [States, Fintype.card_prod, Fintype.card_pi, Finset.prod_mul_distrib]
  have hb := Nat.mul_le_mul a b
  rw [← pow_add] at hb
  convert hb using 2
  omega
end

theorem profile_card {W : ℕ} (hw : energy w ≤ W) :
    Fintype.card (Profiles w) ≤ 2^(12*(mass I E + Nat.sqrt (mass I E*W))) := by
  apply states_card (w := w) id le_rfl hw
  rw [Finset.sum_comm]
  exact hw

theorem group_card (v : A × A ≃ I) (i : A) {W : ℕ} (hw : energy w ≤ W) :
    let u := mass I E / Fintype.card A
    Fintype.card (Group v w i) ≤ 2^(12*(u + Nat.sqrt (u*W))) := by
  have ha : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨i⟩
  have h : Fintype.card A * Fintype.card I * Fintype.card E ≤ mass I E / Fintype.card A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    unfold mass
    rw [← Fintype.card_congr v, Fintype.card_prod]
    exact le_of_eq (by ac_rfl)
  have single (f : I → ℕ) : (∑ j, f (v (i,j))) ≤ ∑ a, f a := by
    rw [sum_axes v f]
    exact Finset.single_le_sum (f := fun a => ∑ j, f (v (a,j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply states_card (w := w) (fun j => v (i,j)) h
  · exact (single (fun a => ∑ j, ∑ e, w a j e)).trans hw
  · have ho := single (fun a => ∑ j, ∑ e, w j a e)
    apply ho.trans
    rw [Finset.sum_comm]
    exact hw

end Thirteen.Clique
