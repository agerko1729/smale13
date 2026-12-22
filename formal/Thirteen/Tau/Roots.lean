module

public import Thirteen.Basic
public import Thirteen.Tau.Statement
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators
open Set

/-- Adjacent sign changes give distinct positive roots by the intermediate value theorem. -/
theorem count_roots {R : ℕ} (hr : 0 < R) (f : Polynomial ℝ) (x : Fin (R+1) → ℝ)
    (hx : StrictMono x) (hp : ∀ u, 0 < x u) (hs : Alternates (fun i => f.eval (x i))) :
    f ≠ 0 ∧ R ≤ (f.roots.toFinset.filter (fun u => 0 < u)).card := by
  have hn : f ≠ 0 := by
    intro h
    have := hs ⟨0,hr⟩
    simp [h] at this
  have hz (i : Fin R) : ∃ z ∈ Ioo (x i.castSucc) (x i.succ), f.eval z = 0 := by
    have hab : x i.castSucc ≤ x i.succ := hx.monotone (by exact Nat.le_succ _)
    rcases mul_neg_iff.mp (hs i) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Ioo' hab f.continuousOn ⟨hb,ha⟩
    · exact intermediate_value_Ioo hab f.continuousOn ⟨ha,hb⟩
  choose z hi he using hz
  have ht : StrictMono z := by
    intro i j hij
    have hj : i.succ ≤ j.castSucc := hij
    exact ((hi i).2.trans_le (hx.monotone hj)).trans (hi j).1
  have hsub : Finset.univ.image z ⊆ f.roots.toFinset.filter (fun u => 0 < u) := by
    rintro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ?_, (hp _).trans (hi i).1⟩
    exact (Polynomial.mem_roots hn).mpr (he i)
  refine ⟨hn,?_⟩
  simpa only [Finset.card_image_of_injective _ ht.injective, Finset.card_fin] using
    Finset.card_le_card hsub

theorem real_of_integer (h : IntegerCounterexamples) : RealCounterexamples := by
  intro C p
  obtain ⟨k,m,t,hk,hm,ht,P,hs,hn,hr⟩ := h C p
  refine ⟨k,m,t,hk,hm,ht,fun i j => (P i j).map (Int.castRingHom ℝ),?_,?_⟩
  · intro i j
    exact (Finset.card_le_card (Polynomial.support_map_subset _ _)).trans (hs i j)
  · simp only [Polynomial.map_sum, Polynomial.map_prod] at hn hr
    exact ⟨hn,hr.trans_le (Finset.card_filter_le _ _)⟩

end Thirteen.Tau
