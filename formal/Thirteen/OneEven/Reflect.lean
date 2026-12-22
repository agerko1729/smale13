module

public import Thirteen.Tuning.Pairing
public import Thirteen.Classic.Negation

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Polynomial

def reflected (f : Polynomial ℝ) := -f.comp (-X)

@[simp] theorem reflected_eval (f : Polynomial ℝ) (x : ℝ) :
    (reflected f).eval x = -f.eval (-x) := by simp [reflected]

theorem reflected_excursion {f : Polynomial ℝ} {μ σ u l : ℝ} (h : Excursion f μ σ u l) :
    Excursion (reflected f) μ (-σ) (-l) (-u) := by
  have he : profile (reflected f) (-σ) = -profile f σ := by
    ext t
    simp [profile]
  obtain ⟨T,hT,U,L,hu,hl,rfl,rfl⟩ := h
  exact ⟨T,hT,-L,-U,he ▸ hl.neg,he ▸ hu.neg,rfl,rfl⟩

/-- Continuous inversion on a subinterval of the image. -/
theorem invert {a b c d : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn u (Icc a b)) (hm : StrictMonoOn u (Icc a b))
    (hl : u a ≤ c) (hr : d ≤ u b) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc c d) ∧ StrictMonoOn v (Icc c d) ∧
      ∀ t ∈ Icc c d, v t ∈ Icc a b ∧ u (v t) = t := by
  let v := fun t => Classical.epsilon (fun z => z ∈ Icc a b ∧ u z = t)
  have hv (t : ℝ) (ht : t ∈ Icc c d) : v t ∈ Icc a b ∧ u (v t) = t :=
    Classical.epsilon_spec (intermediate_value_Icc hab hc ⟨hl.trans ht.1,ht.2.trans hr⟩)
  refine ⟨v,?_,?_,hv⟩
  · intro t ht
    apply tendsto_order.mpr
    constructor
    · intro x hx
      rcases lt_or_ge x a with ha | ha
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact ha.trans_le (hv y hy).1.1
      have hx' : x ∈ Icc a b := ⟨ha,hx.le.trans (hv t ht).1.2⟩
      have hlt := (hm hx' (hv t ht).1 hx).trans_eq (hv t ht).2
      filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds]
        with y hy hy'
      exact (hm.lt_iff_lt hx' (hv y hy).1).mp (hy'.trans_eq (hv y hy).2.symm)
    · intro x hx
      rcases lt_or_ge b x with hb | hb
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hv y hy).1.2.trans_lt hb
      have hx' : x ∈ Icc a b := ⟨(hv t ht).1.1.trans hx.le,hb⟩
      have hlt := (hv t ht).2.symm.trans_lt (hm (hv t ht).1 hx' hx)
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds]
        with y hy hy'
      exact (hm.lt_iff_lt (hv y hy).1 hx').mp ((hv y hy).2.trans_lt hy')
  · intro x hx y hy hxy
    exact (hm.lt_iff_lt (hv x hx).1 (hv y hy).1).mp (by rwa [(hv x hx).2,(hv y hy).2])

/-- Comparing inverse arguments at a common upper ordinate between two samples. -/
theorem compare_inv {a b x y r s t : ℝ} {U V L M : ℝ → ℝ}
    (hu : StrictMonoOn U (Icc a b)) (hv : StrictMonoOn V (Icc a b))
    (hl : StrictAntiOn L (Icc a b)) (hm : StrictAntiOn M (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : L x = M y)
    (hr : r ∈ Icc a b ∧ U r = t) (hs : s ∈ Icc a b ∧ V s = t)
    (hlt : V y < U x) (ht : t ∈ Icc (V y) (U x)) :
    M s < L r := by
  have h₁ := (hu.le_iff_le hr.1 hx).mp (hr.2.trans_le ht.2)
  have h₂ := (hv.le_iff_le hy hs.1).mp (ht.1.trans_eq hs.2.symm)
  rcases h₁.eq_or_lt with rfl | h₁
  · have h₂' := (hv.lt_iff_lt hy hs.1).mp ((hlt.trans_eq hr.2).trans_eq hs.2.symm)
    exact (hm hy hs.1 h₂').trans_eq he.symm
  · exact (hm.antitoneOn hy hs.1 h₂).trans_lt (he.symm.trans_lt (hl hr.1 hx h₁))

/-- Change the common lower ordinate into a common upper ordinate and
invert both coordinates. This permits use of the negative-ray return map. -/
theorem reflected_pair {F : Polynomial ℝ} {μ a b : ℝ} {R : ℕ} (hR : 0 < R)
    {U V L M : ℝ → ℝ} (hc : ContinuousOn U (Icc a b)) (hd : ContinuousOn V (Icc a b))
    (hM : ContinuousOn M (Icc a b))
    (hu : StrictMonoOn U (Icc a b)) (hv : StrictMonoOn V (Icc a b))
    (hl : StrictAntiOn L (Icc a b)) (hm : StrictAntiOn M (Icc a b))
    (he : ∀ t ∈ Icc a b, Excursion F μ 1 (U t) (L t) ∧ Excursion F μ (-1) (V t) (M t))
    (X Y : Fin (R+1) → ℝ) (hx : StrictMono X) (hy : StrictMono Y)
    (hin : ∀ i, X i ∈ Icc a b ∧ Y i ∈ Icc a b ∧ L (X i) = M (Y i))
    (hs : Alternates (fun i => U (X i)-V (Y i))) : Paired (reflected F) μ R := by
  let c := max (U a) (V a)
  let d := min (U b) (V b)
  have hab := (hin 0).1.1.trans (hin 0).1.2
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have H₁ (i : Fin (R+1)) : U (X i) ∈ Icc (U a) (U b) :=
    ⟨hu.monotoneOn ha (hin i).1 (hin i).1.1,hu.monotoneOn (hin i).1 hb (hin i).1.2⟩
  have H₂ (i : Fin (R+1)) : V (Y i) ∈ Icc (V a) (V b) :=
    ⟨hv.monotoneOn ha (hin i).2.1 (hin i).2.1.1,hv.monotoneOn (hin i).2.1 hb (hin i).2.1.2⟩
  have hcd : c ≤ d := by
    let i : Fin R := ⟨0,hR⟩
    have h₁ := H₁ i.castSucc
    have h₂ := H₂ i.castSucc
    have h₃ := H₁ i.succ
    have h₄ := H₂ i.succ
    have h₅ := mul_neg_iff.mp (hs i)
    dsimp only at h₅
    dsimp only [c,d]
    rw [max_le_iff,le_min_iff,le_min_iff]
    simp only [mem_Icc] at h₁ h₂ h₃ h₄
    grind
  obtain ⟨u,_,hu',ui⟩ := invert hab hc hu (le_max_left _ _) (min_le_left _ _) (c := c) (d := d)
  obtain ⟨v,vc,hv',vi⟩ := invert hab hd hv (le_max_right _ _) (min_le_right _ _) (c := c) (d := d)
  let T := fun i => min d (max (U (X i)) (V (Y i)))
  have ht (i : Fin (R+1)) : T i ∈ Icc c d :=
    ⟨le_min hcd (max_le_max (H₁ i).1 (H₂ i).1),min_le_left _ _⟩
  have ht' (i : Fin (R+1)) :
      T i ∈ Icc (min (U (X i)) (V (Y i))) (max (U (X i)) (V (Y i))) :=
    ⟨le_min (min_le_min (H₁ i).2 (H₂ i).2) min_le_max,min_le_right _ _⟩
  let A := fun t => -M (v t)
  let B := fun t => -L (u t)
  have hp (i : Fin (R+1)) (h : 0 < U (X i)-V (Y i)) : 0 < A (T i)-B (T i) := by
    have hh := sub_pos.mp h
    have h₁ := compare_inv hu hv hl hm (hin i).1 (hin i).2.1 (hin i).2.2 (ui _ (ht i)) (vi _ (ht i)) hh
      (by simpa only [min_eq_right hh.le,max_eq_left hh.le] using ht' i)
    exact sub_pos.mpr (neg_lt_neg h₁)
  have hn (i : Fin (R+1)) (h : U (X i)-V (Y i) < 0) : A (T i)-B (T i) < 0 := by
    have hh := sub_neg.mp h
    have h₁ := compare_inv hv hu hm hl (hin i).2.1 (hin i).1 (hin i).2.2.symm (vi _ (ht i)) (ui _ (ht i)) hh
      (by simpa only [min_eq_left hh.le,max_eq_right hh.le] using ht' i)
    exact sub_neg.mpr (neg_lt_neg h₁)
  have hsg : Alternates (fun i => A (T i)-B (T i)) := by
    intro i
    rcases mul_neg_iff.mp (hs i) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact mul_neg_of_pos_of_neg (hp _ h₁) (hn _ h₂)
    · exact mul_neg_of_neg_of_pos (hn _ h₁) (hp _ h₂)
  have htm : StrictMono T := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply lt_of_le_of_ne
    · exact min_le_min le_rfl (max_le_max
        (hu (hin _).1 (hin _).1 (hx Fin.castSucc_lt_succ)).le
        (hv (hin _).2.1 (hin _).2.1 (hy Fin.castSucc_lt_succ)).le)
    · intro h
      have ht'' := hsg i
      dsimp only at ht''
      rw [h] at ht''
      exact (not_lt_of_ge (mul_self_nonneg _)) ht''
  refine ⟨c,d,A,B,T,(hM.comp vc fun _ h => (vi _ h).1).neg,?_,?_,?_,htm,ht,hsg⟩
  · exact fun _ h _ h' hh => neg_lt_neg (hm (vi _ h).1 (vi _ h').1 (hv' h h' hh))
  · exact fun _ h _ h' hh => neg_lt_neg (hl (ui _ h).1 (ui _ h').1 (hu' h h' hh))
  · intro t h
    have h₁ := reflected_excursion (he _ (vi _ h).1).2
    have h₂ := reflected_excursion (he _ (ui _ h).1).1
    rw [neg_neg,(vi _ h).2] at h₁
    rw [(ui _ h).2] at h₂
    exact ⟨-t,h₁,h₂⟩

end Thirteen.Classic.OneEven
