module

public import Thirteen.Alphabet.Pack
public import Thirteen.Sums.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open scoped BigOperators
section


open Graph (merge Wire)

abbrev Word (r w : ℕ) := Bool × Fin 3 × Fin (r*r) × Fin (3*(r*r)/w+1)
abbrev Port (r w : ℕ) := Bool × Fin 3 × Bool × Fin r × Fin (3*(r*r)/w+1)

def quotient {r : ℕ} (w : ℕ) (k : Fin (3*(r*r)+1)) : Fin (3*(r*r)/w+1) :=
  ⟨k.val/w, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩

def pack (r w : ℕ) (hw : 0 < w) : Pack (Wire r) (Word r w) w where
  block v := (v.1,v.2.1,v.2.2.1, quotient w v.2.2.2)
  index v := ⟨v.2.2.2.val % w,Nat.mod_lt _ hw⟩
  inject := by
    rintro ⟨a,b,c,k⟩ ⟨d,e,f,l⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq, quotient] at h
    obtain ⟨⟨rfl,rfl,rfl,hq⟩,hm⟩ := h
    have hl : k = l := Fin.ext (by
      rw [← Nat.div_add_mod k.val w, hq, hm, Nat.div_add_mod])
    rw [hl]

def portWord {r w : ℕ} (a : Fin r) (p : Port r w) : Word r w :=
  (p.1, p.2.1, if p.2.2.1 then merge a p.2.2.2.1 else merge p.2.2.2.1 a, p.2.2.2.2)

def scope {r : ℕ} (w : ℕ) (a : Fin r) : Finset (Word r w) := Finset.univ.image (portWord a)

theorem local_table {r w : ℕ} (hw : 0 < w) (a : Fin r) (x y : Wire r → Bool)
    (h : ∀ v, (pack r w hw).block v ∈ scope w a → x v = y v) :
    Graph.table a x = Graph.table a y := by
  apply Graph.table_local
  intro v hv
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
  apply h
  exact Finset.mem_image.mpr
    ⟨(p.1,p.2.1,p.2.2.1,p.2.2.2.1,quotient w p.2.2.2.2),Finset.mem_univ _,rfl⟩

def budget (r w : ℕ) : ℕ := 12 * (r*r) * (3*(r*r)/w+1)

theorem scope_card {r : ℕ} (w : ℕ) (a : Fin r) :
    (scope w a).card ≤ 12 * r * (3*(r*r)/w+1) := by
  unfold scope
  refine le_trans Finset.card_image_le ?_
  simp only [Finset.card_univ, Port, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  apply le_of_eq
  ring

theorem sparse {r J : ℕ} (w : ℕ) (hJ : J ≤ r) :
    SparseIncidence (budget r w) 1 J (Word r w) (Fin r) (scope w) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
  · simp only [Word, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, budget]
    rw [show 2 * (3 * (r*r * (3*(r*r)/w+1))) = 6 * (r*r) * (3*(r*r)/w+1) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · calc
      _ ≤ ∑ _ : Fin r, 12 * r * (3*(r*r)/w+1) := Finset.sum_le_sum fun a _ => scope_card w a
      _ = 1 * budget r w := by simp [budget]; ring
  · intro a
    calc
      _ ≤ 12 * r * (3*(r*r)/w+1) * r := Nat.mul_le_mul (scope_card w a) hJ
      _ = budget r w := by unfold budget; ring
  · intro v
    have h : (Finset.univ.filter (fun a => v ∈ scope w a)).card ≤ r := by
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    calc
      _ ≤ r*r := Nat.mul_le_mul h hJ
      _ ≤ budget r w := (Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))




open Sums (radix bits)

theorem budget_range {w h : ℕ} (hw : 0 < w) (hh : w ≤ h) :
    let r := radix h
    r ≤ budget r w ∧ Graph.budget r ≤ budget r w*w ∧ budget r w*w ≤ 100*bits h := by
  let r := radix h
  have hr : h+1 < r := Nat.lt_two_pow_self
  have hm : r ≤ r*r := Nat.le_mul_of_pos_right _ (by omega)
  have hh' : 3*(r*r)+1 ≤ (3*(r*r)/w+1)*w := by
    rw [mul_comm _ w]
    exact Nat.lt_mul_div_succ _ hw
  have he : (3*(r*r)/w+1)*w ≤ 4*(r*r) := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (3*(r*r)) w
    omega
  refine ⟨?_,?_,?_⟩
  · exact (hm.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 12))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact (Nat.mul_le_mul_left _ hh').trans_eq (mul_assoc _ _ _).symm
  · calc
      _ = 12*(r*r)*((3*(r*r)/w+1)*w) := mul_assoc ..
      _ ≤ 12*(r*r)*(4*(r*r)) := Nat.mul_le_mul_left _ he
      _ = 96*bits h := by
        unfold r radix bits
        rw [pow_succ,show 16^h = (2^h)^4 by
          change (2^4)^h = _
          rw [← pow_mul, ← pow_mul, mul_comm]]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end
end Thirteen.Alphabet
