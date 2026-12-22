module

public import Thirteen.OneEven.Acts
public import Thirteen.OneEven.Degree
public import Thirteen.OneEven.Integer

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
set_option exponentiation.threshold 1024
open Set Polynomial Tuning

theorem zero_count {D : ℕ} (hD : Odd D) (hd : 3 < D) : Count D 0 := by
  let f : Polynomial ℝ := X^D + X^2
  have hle : (X^2 : Polynomial ℝ).natDegree < (X^D : Polynomial ℝ).natDegree := by
    rw [natDegree_X_pow,natDegree_X_pow]
    omega
  have h0 : 0 ≠ D := by omega
  have h1 : 1 ≠ D := by omega
  have h2 : 2 ≠ D := by omega
  have hm : f.Monic := by
    unfold f Monic
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hle)]
    simp
  have hh : f.natDegree = D := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt hle,natDegree_X_pow]
  have he (j : ℕ) : f.coeff j = (if j = D then 1 else 0) + (if j = 2 then 1 else 0) := by
    simp [f,coeff_X_pow]
  refine ⟨f,hm,hh,by simp [←coeff_zero_eq_eval_zero,he,h0],by simp [he,h1],?_,?_,
    Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · refine ⟨by simp [he,h2],?_⟩
    intro j hj hj'
    have hne : j ≠ D := by obtain ⟨_,h⟩ := hj; obtain ⟨_,h'⟩ := hD; omega
    simp [he,hne,hj']
  · intro j
    refine ⟨(if j = D then 1 else 0) + (if j = 2 then 1 else 0),?_⟩
    simp [he]

/-- Two scalar words can be compared by a primitive with zero linear
coefficient and positive quadratic part as its only even term. -/
theorem realize_two_words_explicit {D m J R : ℕ} (hD : Odd D) (hd : (101*(m+3)*(J+1))^1016 ≤ D)
    (w₁ w₂ : List Letter) (h₁ : w₁.length ≤ J) (h₂ : w₂.length ≤ J)
    (dg₁ : ∀ g ∈ w₁, g.Q.natDegree ≤ m) (dg₂ : ∀ g ∈ w₂, g.Q.natDegree ≤ m)
    (X A B : Fin (R+1) → ℝ) (hx : StrictMono X) (hp : 0 < X 0)
    (ha : ∀ i, Passes w₁ (X i) (A i)) (hb : ∀ i, Passes w₂ (X i) (B i))
    (hs : Alternates (fun i => A i - B i)) : Count D R := by
  have hd' : 3 < D := by
    have ht := (budget_large m J).trans ((Nat.le_self_pow (by decide : 1016 ≠ 0) _).trans hd)
    omega
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact zero_count hD hd'
  let K := Wells.layout J w₁ w₂ dg₁ dg₂
  obtain ⟨H⟩ := board_of K (fun q _ => polynomial K ((size_bound m J).trans_le hd) q)
    (performs K true w₁ h₁ (fun _ => rfl)) (performs K false w₂ h₂ (fun _ => rfl))
  exact H.count hd' hD hR hx hp ha hb hs

theorem realize_two_words : ∃ p : ℕ, ∀ Q L R D : ℕ, Odd D → (101*(Q+3)*(L+1))^p ≤ D →
    ∀ w₁ w₂ : List Letter, w₁.length ≤ L → w₂.length ≤ L →
    (∀ g ∈ w₁, g.Q.natDegree ≤ Q) → (∀ g ∈ w₂, g.Q.natDegree ≤ Q) →
    ∀ X A B : Fin (R+1) → ℝ, StrictMono X → 0 < X 0 →
    (∀ i, Passes w₁ (X i) (A i)) → (∀ i, Passes w₂ (X i) (B i)) →
    Alternates (fun i => A i - B i) → Count D R :=
  ⟨1016,fun _ _ _ _ => realize_two_words_explicit⟩

#print axioms realize_two_words

end Thirteen.Classic.OneEven
