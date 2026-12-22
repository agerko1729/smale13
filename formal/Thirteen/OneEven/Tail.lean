module

public import Thirteen.OneEven.Frame
public import Thirteen.OneEven.Recenter

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

variable {m n : ℕ} (K : Wells.Board m n) {y : Knobs} {q : ℕ → Param}

def leak (h t : ℝ) := ∑ i : Site n, token K i h t / raw m i (mark i)
@[simp] theorem leak_zero (t : ℝ) : leak K 0 t = 0 := by simp [leak]
theorem leak_sm : Continuous (Function.uncurry (leak K)) := by
  unfold Function.uncurry leak
  apply continuous_finsetSum
  intro i _
  exact (token_sm K i).continuous.div_const _
theorem layer_le (s : Bool) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 2) (i : Site n) :
    slot m i (arg s t)*token K i h t ≤ layers K s h t :=
  Finset.single_le_sum (fun j _ => mul_nonneg (slot_nn m j (arg_bound s ht).value)
    (token_nn K j hh t)) (Finset.mem_univ i)

theorem leak_bound (s : Bool) {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 2) :
    layers K (!s) h t ≤ (1-wave m n (arg s t))*leak K h t := by
  rw [layers,leak,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [arg_flip]
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using
    mul_le_mul_of_nonneg_right (slot_le m i (arg_bound s ht).value) (token_nn K i hh t)

def allowance (s : Bool) (q : Param) (t : ℝ) :=
  (1-t)*(plate m n).margin s q.2 t - leak K q.1 t

theorem allowance_cont (s : Bool) : Continuous (Function.uncurry (allowance K s)) := by
  have hr : Continuous (fun u : Param × ℝ => (plate m n).r s u.2) :=
    ((plate m n).smooth s).continuous.comp continuous_snd
  have hd : Continuous (fun u : Param × ℝ => bias s (totalScale m n) u.1.2 u.2) :=
    (bias_sm s _).continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have he : Continuous (fun u : Param × ℝ => leak K u.1.1 u.2) :=
    (leak_sm K).comp (continuous_fst.fst.prodMk continuous_snd)
  unfold Function.uncurry allowance Panel.margin
  fun_prop

theorem allowance_good (s : Bool) (i : Site n) (hy : y ∈ Knobs.square 1) (h : Path atTop q y) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (37/40),
      token K i (q j).1 t ≤ allowance K s (q j) t := by
  suffices ∀ᶠ u in 𝓝 (0,y), ∀ t ∈ Icc 0 (37/40), token K i u.1 t ≤ allowance K s u t from
    h.lim.eventually this
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hc : Continuous (fun u : Param × ℝ => token K i u.1.1 u.2) :=
    (token_sm K i).continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  have ht' : t ∈ Icc 0 2 := ⟨ht.1,by linarith [ht.2]⟩
  have hp : token K i 0 t < allowance K s (0,y) t := by
    rw [token_zero,allowance,leak_zero,sub_zero]
    exact mul_pos (by linarith [ht.2]) (by linarith [((plate m n).margin_rng s hy ht').1])
  exact (hc.continuousAt.eventually_lt (allowance_cont K s).continuousAt hp).mono (fun _ hu => hu.le)

theorem coeff_pos (i : Site n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ cell i,
      c ≤ 1-wave m n (arg i.1 t)+slot m i (arg i.1 t) := by
  let f := fun t => 1-wave m n (arg i.1 t)+slot m i (arg i.1 t)
  have hc : Continuous f :=
    ((continuous_const.sub (wave_sm m n).continuous).add (slot_sm m i).continuous).comp
      (arg_sm i.1).continuous
  obtain ⟨u,hu,he⟩ := (isCompact_Icc : IsCompact (cell i)).exists_isMinOn
    ⟨center i,(center_inner i).1.le,(center_inner i).2.le⟩ hc.continuousOn
  refine ⟨f u,?_,fun _ h => he h⟩
  have ht := span_rng _ (cell_sub i hu)
  have hx := (arg_bound i.1 (t := u) ⟨by linarith [ht.1],by linarith [ht.2]⟩).value
  unfold f
  by_cases h : arg i.1 u = mark i
  · simp [h]
  · have hi : ∀ j : Site n, arg i.1 u ≠ mark j := by
      intro j e
      exact h ((cell_unique hu e) ▸ e)
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (wave_lt m n hx hi)) (slot_nn m i hx)

theorem layer_tail (i : Site n) (hy : y ∈ Knobs.square 1) (h : Path atTop q y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i,
      (family K i.1).p (q j) t ≤ -c*token K i (q j).1 t := by
  obtain ⟨c,hc,hc'⟩ := coeff_pos (m := m) i
  refine ⟨c,hc,?_⟩
  filter_upwards [h.pos,allowance_good K i.1 i hy h] with j hj ha t ht
  have hh := span_rng _ (cell_sub i ht)
  have ht' : t ∈ Icc 0 (37/40) := ⟨by linarith [hh.1],hh.2⟩
  have ht'' : t ∈ Icc 0 2 := ⟨ht'.1,by linarith [hh.2]⟩
  have hi : 0 ≤ 1-wave m n (arg i.1 t) :=
    sub_nonneg.mpr ((le_abs_self _).trans (wave_le m n (arg_bound _ ht'').value))
  have h₁ := mul_le_mul_of_nonneg_right (hc' t ht) (token_nn K i hj t)
  have h₂ := mul_le_mul_of_nonneg_left (ha t ht') hi
  have h₃ := layer_le K i.1 hj ht'' i
  have h₄ := leak_bound K i.1 hj ht''
  change formula K _ _ _ ≤ _
  rw [formula,Panel.factor]
  unfold allowance at h₂
  change (t-1)*(1-wave m n (arg i.1 t))*(plate m n).margin i.1 (q j).2 t -
    layers K i.1 (q j).1 t + layers K (!i.1) (q j).1 t ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem tail_some (i : Site n) (hy : y ∈ Knobs.square 1) (h : Path atTop q y)
    {g : Letter} (hg : K.entry i = some g) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i,
      (family K i.1).p (q j) t / rho m (q j).1 ≤ 1-c*g.Q.eval ((center i-t)/(g.c*(q j).1)) := by
  obtain ⟨c,hc,hh⟩ := layer_tail K i hy h
  refine ⟨c,hc,?_⟩
  filter_upwards [h.pos,hh] with j hj hh' t ht
  have hd := hh' _ ht
  rw [token,hg,Wells.kernel_value g (K.degree i g hg) _ _ hj.ne'] at hd
  apply (div_le_iff₀ (rho_pos m hj)).mpr
  linarith [rho_pos m hj]

theorem tail_of {a b : ℝ} {f : Family} (h : Path atTop q y)
    (hh : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, f.p (q j) t ≤ -c*(q j).1^(2*m+2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      f.p (q j) t / rho m (q j).1 ≤ 1-c/(q j).1^2 := by
  obtain ⟨c,hc,hh⟩ := hh
  refine ⟨c,hc,?_⟩
  filter_upwards [h.pos,hh] with j hj hh' t ht
  apply (div_le_iff₀ (rho_pos m hj)).mpr
  have he : c/(q j).1^2*rho m (q j).1 = c*(q j).1^(2*m+2) := by
    rw [rho,show 2*m+4 = (2*m+2)+2 by omega,pow_add]
    field_simp
  linarith [rho_pos m hj,hh' t ht]

theorem tail_none (i : Site n) (hy : y ∈ Knobs.square 1) (h : Path atTop q y)
    (hg : K.entry i = none) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ cell i,
      (family K i.1).p (q j) t / rho m (q j).1 ≤ 1-c/(q j).1^2 := by
  apply tail_of h
  simpa only [cell,token,hg,Wells.kernel] using layer_tail K i hy h

theorem neg (s : Bool) (hy : y ∈ Knobs.square 1) {t : ℝ} (ht : t ∈ Ico 0 1)
    (he : t ≤ foot s ∨ foot s+1/8 ≤ t) : (family K s).p (0,y) t < 0 := by
  have ht' : t ∈ Icc 0 2 := ⟨ht.1,by linarith [ht.2]⟩
  have h : wave m n (arg s t) < 1 := by
    apply wave_lt _ _ (arg_bound _ ht').value
    intro i h
    obtain ⟨rfl,rfl⟩ := arg_eq_mark ht.1 h
    rcases he with h₁ | h₁ <;> linarith [(center_span i).1,(center_span i).2]
  rw [family_zero,Panel.factor]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (sub_pos.mpr h))
    (by linarith [((plate m n).margin_rng s hy ht').1])

theorem side_tail (s : Bool) (hy : y ∈ Knobs.square 1) (h : Path atTop q y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (foot s),
      (family K s).p (q j) t / rho m (q j).1 ≤ 1-c/(q j).1^2 := by
  apply tail_of h
  suffices ∀ᶠ u in 𝓝 (0,y), ∀ t ∈ Icc 0 (foot s), (family K s).p u t ≤ -1*u.1^(2*m+2) from
    ⟨1,zero_lt_one,h.lim.eventually this⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have he : t < 1 := ht.2.trans_lt (by cases s <;> norm_num [foot])
  have hc : Continuous (fun u : Param × ℝ => -1*u.1.1^(2*m+2)) := by fun_prop
  have hh := neg K s hy ⟨ht.1,he⟩ (Or.inl ht.2)
  have hh' : (family K s).p (0,y) t < -1*(0:ℝ)^(2*m+2) := by simpa using hh
  exact (((family K s).smooth.continuous.continuousAt (x := ((0,y),t))).eventually_lt hc.continuousAt hh').mono
    (fun _ hu => hu.le)

end Thirteen.Classic.OneEven
