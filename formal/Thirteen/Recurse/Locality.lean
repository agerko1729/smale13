module

public import Thirteen.Recurse.Tables

@[expose] public section

noncomputable section
namespace Thirteen.Recurse

open scoped BigOperators
open Contraction Alphabet
variable {V B F : Type} {I : F → Finset B} {Q m b w R E : ℕ}
  (p : Pack V B w) (S : Split Q R E) (L : Layout I Q m b)
  (j : Fin Q) (A : F → (V → Bool) → ℝ) (e : Sel I (m*2^w)) (v : ℝ)
  (a : Fin m → Label w → Tag Q m b E) (g : Fin m)

private theorem assign_congr (x y : V → Bool) (u : B) (h : ∀ v, p.block v = u → x v = y v) :
    assign p x u = assign p y u := by
  funext i
  by_cases he : ∃ v, (p.block v,p.index v) = (u,i)
  · obtain ⟨v,hv⟩ := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    simpa only [assign_apply] using h v rfl
  · simp only [assign,Function.extend_apply',he,not_false_eq_true]

variable [Fintype F] [DecidableEq F] [DecidableEq B]

theorem table_local (f : Tables F Q m b) (x y : Joint V I w → Bool)
    (h : ∀ u, paint p L j u = g → (jointPack p I).block u ∈ fullScope L f → x u = y u) :
    table p S L j A e v a g f x = table p S L j A e v a g f y := by
  have haux (o : Occ I) (hg : owner L j o.1 = g) (hm : Sum.inr o ∈ fullScope L f) :
      aux x o = aux y o :=
    funext fun i => h (Sum.inr (o,i)) hg hm
  cases f with
  | inl f =>
    simp only [table]
    by_cases hg : owner L j f = g
    · have he : args x f = args y f := by
        funext t
        exact haux ⟨f,t⟩ hg (Finset.mem_image.mpr ⟨_,by simp,rfl⟩)
      rw [he]
    · rw [ite_eq_right hg,ite_eq_right hg]
  | inr k =>
    let X := feature p (part L j) g (original x)
    let Y := feature p (part L j) g (original y)
    have hfill (l : Label w) (t : Mask Q) : fill L (X l) (k,t) = fill L (Y l) (k,t) := by
      by_cases he : ∃ o, L.place o = (k,t)
      · obtain ⟨o,ho⟩ := he
        rw [← ho,fill_place,fill_place]
        let u := idV I o
        change restrict (part L j) g _ u = restrict (part L j) g _ u
        by_cases hg : part L j u = g
        · have hm : Sum.inl u ∈ fullScope L (Sum.inr k) :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o,by simp [ho],rfl⟩)
          have hv : assign p (original x) u = assign p (original y) u :=
            assign_congr p _ _ u (fun v hv => h (Sum.inl v)
              (show part L j (p.block v) = g by rw [hv,hg])
              (show Sum.inl (p.block v) ∈ _ by rwa [hv]))
          simp only [restrict,hot,hv]
        · simp only [restrict,ite_eq_right hg]
      · simp [fill,Function.extend_apply',he]
    have htag (l : Label w) : tag S L (X l) k = tag S L (Y l) k := by
      funext u t
      simp only [tag,hfill]
    have he : gate p S L j a g k x = gate p S L j a g k y := by
      change (if ∀ l, tag S L (X l) k = a g l k then 1 else 0) = _
      simp only [htag]
      rfl
    simp only [table,he]
    apply congrArg
    apply Finset.prod_congr rfl
    intro o _
    by_cases ho : (L.place o).1 = k
    swap
    · rw [ite_eq_right ho,ite_eq_right ho]
    rw [ite_eq_left ho,ite_eq_left ho]
    have hs (l : Label w) : signal S L o (X l) = signal S L o (Y l) := by
      simp only [signal,ho,hfill]
    have hq (l : Label w) (b' : Fin m → Tag Q m b E) :
        query S L j o b' (X l) = query S L j o b' (Y l) := by
      simp only [query,ho,hfill]
    have hc : localCorr (scheme S L) j e v o g X = localCorr (scheme S L) j e v o g Y := by
      unfold localCorr
      cases e o
      · rfl
      · simp only [shift,scheme,hs]
    unfold row
    apply congrArg₂ (· * ·) _ hc
    by_cases hg : owner L j o.1 = g
    · have ha := haux o hg (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o,by simp [ho],rfl⟩))
      rw [ha,ite_eq_left hg,ite_eq_left hg]
      exact congrArg (fun u => base u (aux y o) (e o)) (hq _ _)
    · rw [ite_eq_right hg,ite_eq_right hg]

theorem table_restrict (f : Tables F Q m b) (x : Joint V I w → Bool) :
    table p S L j A e v a g f (restrict (paint p L j) g x) = table p S L j A e v a g f x :=
  table_local p S L j A e v a g f _ _ (fun _ hu _ => ite_eq_left hu)

theorem child_local (f : Tables F Q m b) (x y : Input p L j g → Bool)
    (h : ∀ u, (childPack p L j g).block u ∈ scopes L j g f → x u = y u) :
    child p S L j A e v a g f x = child p S L j A e v a g f y := by
  apply table_local
  intro u hu hm
  simp only [expand,dite_eq_left hu]
  exact h ⟨u,hu⟩ (Finset.mem_subtype.mpr hm)

end Thirteen.Recurse
