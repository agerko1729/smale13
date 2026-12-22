module

public import Thirteen.Contraction.Balance
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


variable {O V F U : Type} [Fintype O]
    [DecidableEq V] [DecidableEq F] [DecidableEq U]

/-- Number of occurrences with a prescribed name. -/
def vol (u : O → V) (v : V) := (Finset.univ.filter fun x => u x = v).card

theorem vol_sum [Fintype V] (u : O → V) :
    ∑ v, vol u v = Fintype.card O := by
  simp [vol, Finset.sum_card_fiberwise_eq_card_filter]

theorem vol_comp [Fintype V] (u : O → V) (v : V → F) (f : F) :
    (∑ x ∈ Finset.univ.filter (fun x => v x = f), vol u x) = vol (v ∘ u) f := by
  simp [vol, Finset.sum_card_fiberwise_eq_card_filter]

/-- Joint occurrence count. -/
def pairvol (u : O → V) (z : O → F) (v : V) (f : F) :=
  vol (fun x => (u x, z x)) (v, f)

theorem pairvol_swap (u : O → V) (z : O → F) (v : V) (f : F) :
    pairvol u z v f = pairvol z u f v := by
  simp [pairvol, vol, and_comm]

theorem pairvol_eq (u : O → V) (z : O → F) (v : V) (f : F) :
    pairvol u z v f =
      ((Finset.univ.filter fun x => u x = v).filter fun x => z x = f).card := by
  simp [pairvol, vol, Finset.filter_filter]

theorem pairvol_sum [Fintype F] (u : O → V) (z : O → F) (v : V) :
    ∑ f, pairvol u z v f = vol u v := by
  simp only [pairvol_eq, Finset.sum_card_fiberwise_eq_card_filter, Finset.mem_univ,
    Finset.filter_true, vol]

theorem pairvol_comp [Fintype F] (u : O → V) (z : O → F) (g : F → U)
    (v : V) (a : U) :
    ∑ f ∈ Finset.univ.filter (fun f => g f = a), pairvol u z v f =
      pairvol u (g ∘ z) v a := by
  simp [pairvol_eq, Finset.sum_card_fiberwise_eq_card_filter]

theorem pairvol_le_left (u : O → V) (z : O → F) (v : V) (f : F) :
    pairvol u z v f ≤ vol u v := by
  rw [pairvol_eq]
  exact Finset.card_filter_le _ _


variable [Fintype V] [Fintype F] [Fintype U] [Nonempty U]
local notation "P" => Fintype.card U

/-- Two rounds of vector balancing give uniform bounds on names and on joint names. -/
theorem schedule (v : O → V) (f : O → F) (N C : ℕ)
    (hn : (C+2)*P^5 ≤ N) (hv : Fintype.card V ≤ N) (ho : Fintype.card O ≤ C*N)
    (hlv : ∀ i, vol v i * ((C+2)*P^5) ≤ N)
    (hlf : ∀ i, vol f i * ((C+2)*P^5) ≤ N) :
    ∃ (u : V → U) (z : F → U), (∀ a, vol u a * P ≤ 2*N) ∧
      ∀ a b, pairvol (u ∘ v) (z ∘ f) a b * P^2 ≤ (C+2)*N := by
  let w (i : V) (b : Bool) := if b then 1 else vol v i
  have hP : 0 < P := Fintype.card_pos
  have hp : (C+1+1) * P^3 * 1^2 ≤ (C+2)*P^5 := by
    simp only [one_pow, mul_one]
    gcongr
    norm_num
  have hw (i : V) (b : Bool) : w i b * ((C+1+1)*P^3*1^2) ≤ N := by
    refine (Nat.mul_le_mul_left _ hp).trans ?_
    cases b
    · exact hlv i
    · simpa [w] using hn
  have ht : ∑ i, ∑ b, w i b ≤ (C+1)*N := by
    simp [w, Finset.sum_add_distrib, vol_sum]
    nlinarith only [hv, ho]
  obtain ⟨u, hu⟩ := balance (β := U) w N (C+1) 1 hw ht
  have hsize (a : U) : vol u a * P ≤ 2*N := by
    have hh := hu true a
    simp [w] at hh
    unfold vol
    omega
  have hvol (a : U) : vol (u ∘ v) a * P ≤ (C+1)*N := by
    have hh := hu false a
    simp only [w, Bool.false_eq_true, ↓reduceIte, mul_one, vol_comp, vol_sum] at hh
    nlinarith only [hh, ho]
  let w' (i : F) (a : U) := pairvol (u ∘ v) f a i
  have hw' (i : F) (a : U) : w' i a * ((C+1+1)*P^3*P^2) ≤ N := by
    have h : w' i a ≤ vol f i := by
      rw [show w' i a = pairvol f (u ∘ v) i a from pairvol_swap _ _ _ _]
      exact pairvol_le_left _ _ _ _
    rw [show (C+1+1)*P^3*P^2 = (C+2)*P^5 by ring]
    exact (Nat.mul_le_mul_right _ h).trans (hlf i)
  have ht' : ∑ i, ∑ a, w' i a ≤ (C+1)*N := by
    rw [Finset.sum_comm]
    simp only [w', pairvol_sum, vol_sum]
    nlinarith only [ho]
  obtain ⟨z, hz⟩ := balance (β := U) w' N (C+1) P hw' ht'
  refine ⟨u, z, hsize, fun a b => ?_⟩
  have hh := hz a b
  simp only [w', pairvol_comp, pairvol_sum] at hh
  nlinarith only [hh, hvol a]

end
end Thirteen.Contraction
