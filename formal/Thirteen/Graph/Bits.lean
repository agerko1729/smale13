module

public import Thirteen.Boolean
public import Thirteen.Graph.Network

@[expose] public section

noncomputable section
namespace Thirteen.Graph
open scoped BigOperators

abbrev Wire (r : ℕ) := Bool × Fin 3 × Fin (r*r) × Fin (3*(r*r)+1)

def decode {r : ℕ} (x : Wire r → Bool) : Symbols r :=
  fun b j i => bitval (fun k => x (b,j,i,k))

theorem decode_exists {r : ℕ} (y : Symbols r)
    (h : ∀ b j i, y b j i < 2^(3*(r*r)+1)) :
    ∃ x : Wire r → Bool, decode x = y := by
  choose f hf using fun b j i => bits_exist (h b j i)
  exact ⟨fun v => f v.1 v.2.1 v.2.2.1 v.2.2.2,
    funext fun b => funext fun j => funext fun i => hf b j i⟩

abbrev Port (r : ℕ) := Bool × Fin 3 × Bool × Fin r × Fin (3*(r*r)+1)

def portWire {r : ℕ} (a : Fin r) (p : Port r) : Wire r :=
  (p.1, p.2.1, if p.2.2.1 then merge a p.2.2.2.1 else merge p.2.2.2.1 a, p.2.2.2.2)

def scope {r : ℕ} (a : Fin r) : Finset (Wire r) := Finset.univ.image (portWire a)

def table {r : ℕ} (a : Fin r) (x : Wire r → Bool) : ℝ := by
  classical
  exact if Checks a (row (decode x) a) (col (decode x) a) then 1 else 0

theorem table_local {r : ℕ} (a : Fin r) (x y : Wire r → Bool)
    (h : ∀ v ∈ scope a, x v = y v) : table a x = table a y := by
  have h' (p : Port r) : x (portWire a p) = y (portWire a p) :=
    h _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  have hr : row (decode x) a = row (decode y) a := by
    funext b j i
    apply congrArg bitval
    funext k
    exact h' (b,j,true,i,k)
  have hc : col (decode x) a = col (decode y) a := by
    funext b j i
    apply congrArg bitval
    funext k
    exact h' (b,j,false,i,k)
  rw [table, table, hr, hc]

theorem table_good {r : ℕ} (x : Wire r → Bool) (h : Good (decode x)) :
    ∏ a, table a x = 1 := by
  apply Finset.prod_eq_one
  intro a _
  simp [table, h a]

theorem table_bad {r : ℕ} (x : Wire r → Bool) (h : ¬ Good (decode x)) :
    ∏ a, table a x = 0 := by
  unfold Good at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [table, ha])

def budget (r : ℕ) : ℕ := 12 * (r*r) * (3*(r*r)+1)

theorem scope_card {r : ℕ} (a : Fin r) :
    (scope a).card ≤ 12 * r * (3*(r*r)+1) := by
  unfold scope
  refine le_trans Finset.card_image_le ?_
  simp only [Finset.card_univ, Port, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  apply le_of_eq
  ring

theorem sparse {r J : ℕ} (hJ : J ≤ r) :
    SparseIncidence (budget r) 1 J (Wire r) (Fin r) scope table := by
  refine ⟨?_, ?_, ?_, ?_, table_local⟩
  · simp only [Wire, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, budget]
    rw [show 2 * (3 * (r*r * (3*(r*r)+1))) = 6 * (r*r) * (3*(r*r)+1) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · calc
      _ ≤ ∑ _ : Fin r, 12 * r * (3*(r*r)+1) := Finset.sum_le_sum fun a _ => scope_card a
      _ = 1 * budget r := by simp [budget]; ring
  · intro a
    calc
      _ ≤ 12 * r * (3*(r*r)+1) * r := Nat.mul_le_mul (scope_card a) hJ
      _ = budget r := by unfold budget; ring
  · intro v
    have h : (Finset.univ.filter (fun a => v ∈ scope a)).card ≤ r := by
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    calc
      _ ≤ r*r := Nat.mul_le_mul h hJ
      _ ≤ budget r := by unfold budget; nlinarith


/-- Doubling weights for the base layer, in the ordinary integer radix. -/
def place {r : ℕ} (b : Bool) (v : Wire r) : ℕ :=
  if v.1 = b then if v.2.1 = 0 then (2^(r*r))^v.2.2.1.val * 2^v.2.2.2.val else 0 else 0

def total {V : Type} [Fintype V] (d : V → ℕ) (x : V → Bool) : ℕ :=
  ∑ v, if x v then d v else 0

theorem total_place {r : ℕ} (b : Bool) (x : Wire r → Bool) :
    total (place b) x = eval (2^(r*r)) (decode x b 0) := by
  have swap (v : Wire r) : (if x v then place b v else 0) =
      if v.1 = b then if v.2.1 = 0 then
        (2^(r*r))^v.2.2.1.val * (2^v.2.2.2.val * (if x v then 1 else 0)) else 0 else 0 := by
    cases x v <;> simp [place]
  unfold total
  simp_rw [swap]
  simp [Fintype.sum_prod_type, eval, bitval, decode, Finset.mul_sum, Finset.sum_ite_irrel]

theorem total_square {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    {x : Wire r → Bool} (hx : Good (decode x)) :
    total (place true) x = (total (place false) x)^2 := by
  rw [total_place, total_place, good_square hm hm' hx]

theorem bits_accepted {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (ht : t < 2^((r*r)*((r*r)/2))) :
    ∃ x : Wire r → Bool, Good (decode x) ∧ total (place false) x = t := by
  obtain ⟨y, hy, hs, he⟩ := symbols_exist hm hm' t ht
  obtain ⟨x, h⟩ := decode_exists y hs
  refine ⟨x, ?_, ?_⟩
  · rwa [h]
  rw [total_place, h, he]

end Thirteen.Graph
