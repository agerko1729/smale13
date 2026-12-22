module

public import Thirteen.Factory.Shrink

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {m n D : ℕ} (K : Board m n)

theorem outer_bounds (hD : 6 ≤ D) (s : Bool) {q : ℕ → Param}
    (hq : Path atTop q (0,0)) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (1/8),
      bare m n (sign s) (q j).2 t ≤ 0 ∧ (q j).1*surplus D m n s t ≤ 1 := by
  have h₁ : ∀ᶠ u : Knobs in 𝓝 0, ∀ t ∈ Icc 0 (1/8), 0 < adjust m n s u t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact continuousAt_const.eventually_lt (adjust_cont m n s).continuousAt (by simp [adjust])
  have h₂ : ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ Icc 0 (1/8), h*surplus D m n s t < 1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hc : Continuous (fun z : ℝ × ℝ => z.1*surplus D m n s z.2) :=
      continuous_fst.mul ((surplus_smooth D m n s hD).continuous.comp continuous_snd)
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  have hneg (t : ℝ) (ht : t ∈ Icc 0 (1/8)) : background m n t ≤ 0 := by
    have hb := (summit_bounds m n).1
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (root_nonneg m n t))
      (root_summit m n).le
  filter_upwards [hq.knobs.eventually h₁,hq.zero.eventually h₂] with j hj hk t ht
  rw [bare_eq]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (hneg _ ht) (hj t ht).le,(hk t ht).le⟩

theorem kernel_nonneg (i : Site n) (h t : ℝ) (hh : 0 < h) :
    0 ≤ kernel m (K.entry i) (center i.2) h t := by
  cases he : K.entry i with
  | none => exact (pow_pos hh _).le
  | some g =>
    rw [kernel_value g (K.degree i g he) _ _ hh.ne']
    exact mul_nonneg (rho_pos m hh).le (g.nonneg _)

theorem weight_min (m : ℕ) (i : Site n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ cell i.2, c ≤ weight m i i.1 t := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn
    ⟨center i.2,Ioo_subset_Icc_self (center_inner _)⟩ (weight_smooth m i i.1).continuous.continuousOn
  exact ⟨_,weight_pos m i hz,fun t ht => hm ht⟩

theorem tail (hD : 6 ≤ D) (i : Site n) {q : ℕ → Param} (hq : Path atTop q (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i.2,
      (family K D hD i.1).p (q j) t / rho m (q j).1 ≤
        1 - c * kernel m (K.entry i) (center i.2) (q j).1 t / rho m (q j).1 := by
  obtain ⟨c,hc,hw⟩ := weight_min m i
  refine ⟨c,hc,?_⟩
  filter_upwards [outer_bounds (m := m) (n := n) hD i.1 hq,hq.pos] with j hj hp t ht
  have hR := rho_pos m hp
  obtain ⟨h₁,h₂⟩ := hj t ⟨(cell_bounds i.2).1.trans ht.1,ht.2.trans (cell_bounds i.2).2⟩
  have hl : c * kernel m (K.entry i) (center i.2) (q j).1 t ≤
      ∑ l, layer K i.1 l (q j).1 t := by
    exact (mul_le_mul_of_nonneg_right (hw _ ht) (kernel_nonneg K i _ _ hp)).trans
      (Finset.single_le_sum (f := fun l => layer K i.1 l (q j).1 t)
        (fun l _ => layer_nonneg K _ l _ _ hp) (Finset.mem_univ i))
  apply (div_le_iff₀ hR).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  unfold family formula
  dsimp only
  nlinarith only [h₁,hl,mul_le_mul_of_nonneg_left h₂ hR.le]

theorem tail_active (hD : 6 ≤ D) (i : Site n) (g : Letter) (hg : K.entry i = some g)
    {q : ℕ → Param} (hq : Path atTop q (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i.2,
      (family K D hD i.1).p (q j) t / rho m (q j).1 ≤
        1 - c * g.Q.eval ((center i.2-t)/(g.c*(q j).1)) := by
  obtain ⟨c,hc,hh⟩ := tail K hD i hq
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,hq.pos] with j hj hp t ht
  have h := hj t ht
  rw [hg,kernel_value g (K.degree i g hg) _ _ hp.ne',mul_left_comm c,
    mul_div_cancel_left₀ _ (rho_pos m hp).ne'] at h
  exact h

theorem tail_inactive (hD : 6 ≤ D) (i : Site n) (hg : K.entry i = none)
    {q : ℕ → Param} (hq : Path atTop q (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i.2,
      (family K D hD i.1).p (q j) t / rho m (q j).1 ≤ 1 - c / (q j).1^2 := by
  obtain ⟨c,hc,hh⟩ := tail K hD i hq
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,hq.pos] with j hj hp t ht
  have he : c * kernel m (K.entry i) (center i.2) (q j).1 t / rho m (q j).1 = c/(q j).1^2 := by
    rw [hg,kernel,rho,show 2*m+4=(2*m+2)+2 by omega,pow_add]
    field_simp
    rw [← pow_add]
  exact he ▸ hj _ ht

end Wells

end Thirteen.Classic.Tuning
