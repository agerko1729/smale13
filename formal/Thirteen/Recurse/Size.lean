module

public import Thirteen.Recurse.Data
public import Thirteen.Recurse.Volume

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open scoped BigOperators
section


open Contraction

variable {B F : Type} [Fintype B] [Fintype F] [DecidableEq B] [DecidableEq F]
  {I : F → Finset B} {Q m b N J : ℕ} (L : Layout I Q m b) (j : Fin Q) (g : Fin m)

omit [DecidableEq B] [DecidableEq F] in
theorem size_eq : Fintype.card (Blocks L j g) =
    vol (part L j) g + vol (fun o : Occ I => owner L j o.1) g := by
  simp only [Blocks, Fintype.card_subtype, vol, Finset.card_filter, Fintype.sum_sum_type]
  rfl

theorem width_le (hs : Small N J I) (hJ : 2*2^Q ≤ J) (t : Tables F Q m b) :
    (scopes L j g t).card ≤ J := by
  unfold scopes
  rw [Finset.card_subtype]
  apply (Finset.card_filter_le _ _).trans
  cases t with
  | inl f =>
      exact (Finset.card_image_le.trans_eq (count_f I f)).trans (hs.width f)
  | inr k =>
      have h := capacity L k
      exact ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans h) (Finset.card_image_le.trans h))).trans
          (by simpa only [two_mul] using hJ)

omit [Fintype B] in
theorem full_source (v : B) :
    (Finset.univ.filter fun t => Sum.inl v ∈ fullScope L t).card ≤ vol (idV I) v := by
  let d : Occ I → Tables F Q m b := fun o => Sum.inr (L.place o).1
  let S := (Finset.univ.filter fun o => idV I o = v).image d
  have h : (Finset.univ.filter fun t => Sum.inl v ∈ fullScope L t) ⊆ S := by
    intro t ht
    rw [Finset.mem_filter] at ht
    cases t with
    | inl f => simp [fullScope] at ht
    | inr k =>
      simp only [fullScope,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
        true_and,Sum.inl.injEq,Sum.inr_ne_inl,and_false,exists_false,false_or] at ht
      obtain ⟨o,hk,ho⟩ := ht
      exact Finset.mem_image.mpr ⟨o,by simp [ho],by simp [d,hk]⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

omit [Fintype B] in
theorem full_owner (o : Occ I) :
    (Finset.univ.filter fun t => Sum.inr o ∈ fullScope L t).card ≤ 2 := by
  have h : (Finset.univ.filter fun t => Sum.inr o ∈ fullScope L t) ⊆
      {Sum.inl o.1, Sum.inr (L.place o).1} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    cases t <;> simp [fullScope] at ht <;> simp [ht]
  exact (Finset.card_le_card h).trans (by simp)

omit [Fintype B] in
theorem count_child (v : Blocks L j g) :
    (Finset.univ.filter fun t => v ∈ scopes L j g t).card ≤
      Sum.elim (vol (idV I)) (fun _ => 2) v.1 := by
  simp only [scopes, Finset.mem_subtype]
  cases v.1
  · exact full_source L _
  · exact full_owner L _

theorem degree_le (hs : Small N J I) (hJ : 2 ≤ J) (v : Blocks L j g) :
    (Finset.univ.filter fun t => v ∈ scopes L j g t).card ≤ J := by
  apply (count_child L j g v).trans
  cases v.1
  · exact (count_v I _).trans_le (hs.degree _)
  · exact hJ


theorem total_le : ∑ t, (scopes L j g t).card ≤
    vol (fun o : Occ I => part L j (idV I o)) g +
      2 * vol (fun o : Occ I => owner L j o.1) g := by
  let W : B ⊕ Occ I → ℕ := Sum.elim (vol (idV I)) (fun _ => 2)
  rw [← occ_card, ← vol_sum (idV (scopes L j g))]
  calc
    _ ≤ ∑ v : Blocks L j g, W v :=
      Finset.sum_le_sum fun v _ => (count_v _ v).trans_le (count_child L j g v)
    _ = ∑ v with color L j v = g, W v := (Finset.sum_subtype _ (by simp) _).symm
    _ = (∑ v with part L j v = g, vol (idV I) v) +
        ∑ o : Occ I with owner L j o.1 = g, 2 := by
      rw [Finset.sum_filter,Fintype.sum_sum_type,Finset.sum_filter,Finset.sum_filter]
      rfl
    _ = _ := by
      rw [vol_comp]
      simp only [vol,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
      rfl

/-- The aliases have degree two. Each original variable keeps, at most,
its original degree, and the balanced placement pays for both sets of slots. -/
theorem child_small (L : Layout I Q 64 b) (j : Fin Q) (g : Fin 64)
    (hs : Small N J I) (hJ : 2*2^Q ≤ J)
    (hB : Fintype.card (Box Q 64 b) * 2^Q ≤ 4*N)
    (hg : vol (part L j) g * 64 ≤ 2*N) : Small (N/2) J (scopes L j g) := by
  have ha := (owner_count j g L).trans hB
  have hb := (source_count j g L).trans hB
  refine ⟨?_,?_,width_le L j g hs hJ,degree_le L j g hs ?_⟩
  · rw [size_eq]
    omega
  · have hc := total_le L j g
    omega
  · have : 0 < 2^Q := by positivity
    omega

end
end Thirteen.Recurse
