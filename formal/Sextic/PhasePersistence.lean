module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Stability of finitely many simple real zeros

The tolerance controls the function and the ordinary derivative. A nonzero
ordinary derivative in Lean implies differentiability, so in the intervals
where roots are found, the bounds below already imply continuity.
-/

noncomputable section

open Set Filter Topology

namespace Sextic

/-- Uniform error bounds on values and ordinary derivatives. -/
def C1CloseOn (s : Set ℝ) (f g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ s, |g x - f x| < ε ∧ |deriv g x - deriv f x| < ε

theorem C1CloseOn.mono {s t : Set ℝ} {f g : ℝ → ℝ} {δ ε : ℝ}
    (h : C1CloseOn s f g δ) (ht : t ⊆ s) (hδε : δ ≤ ε) :
    C1CloseOn t f g ε := fun x hx =>
  ⟨(h x (ht hx)).1.trans_le hδε, (h x (ht hx)).2.trans_le hδε⟩

/-- At least `n` distinct simple zeros inside `s`. -/
def HasSimpleZeros (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z : Fin n → ℝ, Function.Injective z ∧
    ∀ i, z i ∈ s ∧ f (z i) = 0 ∧ deriv f (z i) ≠ 0

private theorem regular_interval {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) := by
  have hc : ContinuousOn f (Icc a b) :=
    fun t ht => (differentiableAt_of_deriv_ne_zero (hd t ht)).continuousAt.continuousWithinAt
  refine ⟨hc, ?_⟩
  have aux : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    obtain ⟨c, hcm, hz⟩ := exists_deriv_eq_zero hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) he
    exact hd c ⟨hx.1.trans hcm.1.le, hcm.2.le.trans hy.2⟩ hz
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (aux x hx y hy h he).elim
  · exact h
  · exact (aux y hy x hx h he.symm).elim

private theorem close_ne_zero {x y : ℝ} (h : |y - x| < |x|) : y ≠ 0 := by
  intro he
  rw [he, zero_sub, abs_neg] at h
  exact lt_irrefl _ h

private theorem close_preserves_sign {x y : ℝ} (h : |y - x| < |x|) :
    (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
  constructor
  · intro hx
    rw [abs_of_neg hx, abs_lt] at h
    linarith [h.2]
  · intro hx
    rw [abs_of_pos hx, abs_lt] at h
    linarith [h.1]

/-- A simple zero persists uniquely in a closed interval that can be chosen
inside any prescribed neighborhood of the zero. -/
theorem simple_zero_interval {f : ℝ → ℝ} {x : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x) (hf : f x = 0) (hd : deriv f x ≠ 0)
    (hc : ContinuousAt (deriv f) x) :
    ∃ a b ε : ℝ, x ∈ Ioo a b ∧ Icc a b ⊆ s ∧ 0 < ε ∧
      ∀ g : ℝ → ℝ, C1CloseOn (Icc a b) f g ε →
        ∃ y ∈ Ioo a b, g y = 0 ∧ deriv g y ≠ 0 ∧
          ∀ t ∈ Icc a b, g t = 0 → t = y := by
  let d := |deriv f x| / 2
  have hdpos : 0 < d := half_pos (abs_pos.mpr hd)
  have hnear : {t | d < |deriv f t|} ∈ 𝓝 x :=
    hc.abs (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hd)))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs hnear)
  obtain ⟨a, hla, hax⟩ := exists_between hl
  obtain ⟨b, hxb, hbu⟩ := exists_between hu
  have hab := (hax.trans hxb).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hx : x ∈ Icc a b := ⟨hax.le, hxb.le⟩
  have hsub' : Icc a b ⊆ s ∩ {t | d < |deriv f t|} :=
    fun t ht => hsub ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩
  have hfreg := regular_interval (fun t (ht : t ∈ Icc a b) =>
    abs_pos.mp (hdpos.trans (hsub' ht).2))
  have hfa : f a ≠ 0 := fun he => hax.ne (hfreg.2 ha hx (he.trans hf.symm))
  have hfb : f b ≠ 0 := fun he => hxb.ne' (hfreg.2 hb hx (he.trans hf.symm))
  let ε := min d (min |f a| |f b|)
  refine ⟨a, b, ε, ⟨hax, hxb⟩, fun _ ht => (hsub' ht).1,
    lt_min hdpos (lt_min (abs_pos.mpr hfa) (abs_pos.mpr hfb)), ?_⟩
  intro g hg
  have hdg : ∀ t ∈ Icc a b, deriv g t ≠ 0 := by
    intro t ht
    exact close_ne_zero (((hg t ht).2.trans_le (min_le_left _ _)).trans (hsub' ht).2)
  obtain ⟨hgc, hgi⟩ := regular_interval hdg
  have hga := close_preserves_sign
    ((hg a ha).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hgb := close_preserves_sign
    ((hg b hb).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hz : 0 ∈ g '' Ioo a b := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab hfreg.1 hfreg.2 with hm | hm
    · exact intermediate_value_Ioo hab hgc
        ⟨hga.1 ((hm ha hx hax).trans_eq hf), hgb.2 (hf.symm.trans_lt (hm hx hb hxb))⟩
    · exact intermediate_value_Ioo' hab hgc
        ⟨hgb.1 ((hm hx hb hxb).trans_eq hf), hga.2 (hf.symm.trans_lt (hm ha hx hax))⟩
  obtain ⟨y, hy, hyz⟩ := hz
  exact ⟨y, hy, hyz, hdg y (Ioo_subset_Icc_self hy),
    fun _ ht he => hgi ht (Ioo_subset_Icc_self hy) (he.trans hyz.symm)⟩

/-- One tolerance for a finite family, with each perturbed zero confined to
its own interval. -/
theorem simple_zero_intervals {ι : Type*} [Finite ι] {s : Set ℝ}
    {z : ι → ℝ} {f : ℝ → ℝ} (hi : Function.Injective z)
    (hs : ∀ i, s ∈ 𝓝 (z i)) (hf : ∀ i, f (z i) = 0)
    (hd : ∀ i, deriv f (z i) ≠ 0) (hc : ∀ i, ContinuousAt (deriv f) (z i)) :
    ∃ (a b : ι → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ i, z i ∈ Ioo (a i) (b i) ∧ Icc (a i) (b i) ⊆ s) ∧
      (∀ i j, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      ∀ g : ℝ → ℝ, (∀ i, C1CloseOn (Icc (a i) (b i)) f g ε) →
        ∃ w : ι → ℝ, Function.Injective w ∧ ∀ i,
          w i ∈ Ioo (a i) (b i) ∧ g (w i) = 0 ∧ deriv g (w i) ≠ 0 ∧
            ∀ t ∈ Icc (a i) (b i), g t = 0 → t = w i := by
  classical
  obtain ⟨U, hU, hpair⟩ := (finite_range z).t2_separation
  have hneigh (i : ι) : s ∩ U (z i) ∈ 𝓝 (z i) :=
    inter_mem (hs i) ((hU _).2.mem_nhds (hU _).1)
  choose a b δ hroot hsub hpos husing using
    fun i => simple_zero_interval (hneigh i) (hf i) (hd i) (hc i)
  have hdisj : ∀ i j, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := by
    intro i j hij
    exact (hpair (mem_range_self i) (mem_range_self j) (hi.ne hij)).mono
      ((hsub i).trans inter_subset_right) ((hsub j).trans inter_subset_right)
  have hpos' : ∀ d ∈ range δ, 0 < id d := by
    rintro _ ⟨i, rfl⟩
    exact hpos i
  obtain ⟨ε, hε, hεδ⟩ :=
    (finite_range δ).isCompact.exists_forall_le' continuous_id.continuousOn hpos'
  refine ⟨a, b, ε, hε, fun i => ⟨hroot i, (hsub i).trans inter_subset_left⟩, hdisj, ?_⟩
  intro g hg
  choose w hw hz hder hu using fun i =>
    husing i g ((hg i).mono Subset.rfl (hεδ _ (mem_range_self i)))
  refine ⟨w, ?_, fun i => ⟨hw i, hz i, hder i, hu i⟩⟩
  intro i j he
  by_contra hij
  exact Set.disjoint_left.mp (hdisj i j hij)
    (Ioo_subset_Icc_self (hw i)) (he.symm ▸ Ioo_subset_Icc_self (hw j))

/-- Stability of a lower bound for the number of simple zeros. -/
theorem HasSimpleZeros.persistence {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hz : HasSimpleZeros n s f) (hs : IsOpen s) (hc : ContinuousOn (deriv f) s) :
    ∃ ε > 0, ∀ g : ℝ → ℝ, C1CloseOn s f g ε → HasSimpleZeros n s g := by
  obtain ⟨z, hi, h⟩ := hz
  have hneigh (i : Fin n) := hs.mem_nhds (h i).1
  obtain ⟨a, b, ε, hε, hab, _, huse⟩ := simple_zero_intervals hi hneigh
    (fun i => (h i).2.1) (fun i => (h i).2.2) (fun i => hc.continuousAt (hneigh i))
  refine ⟨ε, hε, ?_⟩
  intro g hg
  obtain ⟨w, hwi, hw⟩ := huse g (fun i => hg.mono (hab i).2 le_rfl)
  exact ⟨w, hwi, fun i =>
    ⟨(hab i).2 (Ioo_subset_Icc_self (hw i).1), (hw i).2.1, (hw i).2.2.1⟩⟩

/-- On a compact set, if the listed interior zeros exhaust the original zero
set, then the surviving zeros also exhaust the perturbed zero set. -/
theorem exact_simple_zeros_persistence {ι : Type*} [Finite ι] {s : Set ℝ}
    {z : ι → ℝ} {f : ℝ → ℝ} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hi : Function.Injective z)
    (hroot : ∀ i, z i ∈ interior s ∧ f (z i) = 0 ∧ deriv f (z i) ≠ 0)
    (hc : ∀ i, ContinuousAt (deriv f) (z i))
    (hfull : ∀ x ∈ s, f x = 0 → x ∈ range z) :
    ∃ ε > 0, ∀ g : ℝ → ℝ, C1CloseOn s f g ε →
      ∃ w : ι → ℝ, Function.Injective w ∧
        (∀ i, w i ∈ interior s ∧ g (w i) = 0 ∧ deriv g (w i) ≠ 0) ∧
        (∀ x ∈ s, g x = 0 → x ∈ range w) := by
  obtain ⟨a, b, ε, hε, hab, _, huse⟩ := simple_zero_intervals hi
    (fun i => isOpen_interior.mem_nhds (hroot i).1)
    (fun i => (hroot i).2.1) (fun i => (hroot i).2.2) hc
  let U := ⋃ i, Ioo (a i) (b i)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have haway : ∀ x ∈ s \ U, 0 < |f x| := by
    intro x hx
    apply abs_pos.mpr
    intro he
    obtain ⟨i, rfl⟩ := hfull x hx.1 he
    exact hx.2 (mem_iUnion_of_mem i (hab i).1)
  obtain ⟨δ, hδ, hbound⟩ :=
    (hs.diff hU).exists_forall_le' (hf.abs.mono sdiff_subset) haway
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro g hg
  obtain ⟨w, hwi, hw⟩ := huse g
    (fun i => hg.mono ((hab i).2.trans interior_subset) (min_le_left _ _))
  refine ⟨w, hwi, fun i =>
    ⟨(hab i).2 (Ioo_subset_Icc_self (hw i).1), (hw i).2.1, (hw i).2.2.1⟩, ?_⟩
  intro x hx he
  have hmem : x ∈ U := by
    by_contra hout
    exact close_ne_zero ((hg x hx).1.trans_le
      ((min_le_right _ _).trans (hbound x ⟨hx, hout⟩))) he
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hmem
  exact ⟨i, ((hw i).2.2.2 x (Ioo_subset_Icc_self hxi) he).symm⟩

end Sextic
