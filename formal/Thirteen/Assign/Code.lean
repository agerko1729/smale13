module

public import Thirteen.Contraction.Partition

@[expose] public section

noncomputable section
namespace Thirteen.Assign
open scoped BigOperators
open Contraction

variable {V F U : Type} [Fintype V] [Fintype F] [Fintype U]
  [DecidableEq V] [DecidableEq F] [DecidableEq U]
  (I : F → Finset V) (p : V → U) (q : F → U)

/-- One bit per argument of each check at vertex j provided by vertex i. -/
abbrev Packet (i j : U) := Part (fun o : Occ I => (p (idV I o), q (idF I o))) (i,j)

def packet (x : V → Bool) (i j : U) : Packet I p q i j :=
  fun o => x (idV I o.val)

omit [Fintype V] [Fintype F] [Fintype U] [DecidableEq V] [DecidableEq F] [DecidableEq U] in
theorem packet_source (x y : V → Bool) (i : U) (h : ∀ v, p v = i → x v = y v) (j : U) :
    packet I p q x i j = packet I p q y i j := by
  funext o
  exact h _ (congrArg Prod.fst o.property)

omit [Fintype V] [Fintype F] [Fintype U] [DecidableEq V] [DecidableEq F] [DecidableEq U] in
theorem packet_target (x y : V → Bool) (f : F)
    (h : ∀ i, packet I p q x i (q f) = packet I p q y i (q f)) :
    ∀ v ∈ I f, x v = y v := by
  intro v hv
  exact congrFun (h (p v)) ⟨⟨f,⟨v,hv⟩⟩,rfl⟩

variable {N : ℕ} {A : F → (V → Bool) → ℝ}

theorem balance [Nonempty U] (hn : 3*(Fintype.card U)^5 ≤ N)
    (hI : SparseIncidence N 1 (3*(Fintype.card U)^5) V F I A) :
    ∃ p : V → U, ∃ q : F → U,
      (∀ i, Fintype.card (Part p i) ≤ 2^(2*N/Fintype.card U)) ∧
      ∀ i j, Fintype.card (Packet I p q i j) ≤ 2^(3*N/(Fintype.card U)^2) := by
  have hk := Fintype.card_pos (α := U)
  obtain ⟨p,q,hp,hq⟩ := schedule (U := U) (idV I) (idF I) N 1
    hn hI.size (occ_card I ▸ hI.total)
    (by simpa only [count_v] using hI.occ) (by simpa only [count_f] using hI.scope)
  refine ⟨p,q,?_,?_⟩
  · intro i
    rw [card_part]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hk).mpr (hp i))
  · intro i j
    unfold Packet
    rw [card_part]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (pow_pos hk 2)).mpr (hq i j))

end Thirteen.Assign
