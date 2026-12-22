module

public import Thirteen.Tuning.Strict
public import Thirteen.Classic.Existence
public import Thirteen.Classic.Negation

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology

variable {μ T : ℝ} {P Q L N : ℝ → ℝ}

theorem Lower.close (hl : Lower μ T P L) (hn : Lower μ T Q N) (hμ : 0 < μ)
    (hT : 0 ≤ T) {e : ℝ} (h : ∀ t ∈ Icc 0 T, |P t-Q t| ≤ e) :
    |L 0-N 0| ≤ e := by
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 T) : P t ≤ Q t+e ∧ Q t ≤ P t+e := by
    obtain ⟨a,b⟩ := abs_le.mp (h t ht)
    constructor <;> linarith
  have a := hl.order (hn.shift e) hμ le_rfl hT le_rfl le_rfl
    (fun t ht => (h₁ t ⟨ht.1.le,ht.2.le⟩).1)
    (show L T ≤ N T+e by rw [hl.peak,hn.peak]; exact (h₁ _ ⟨hT,le_rfl⟩).1)
  have b := hn.order (hl.shift e) hμ le_rfl hT le_rfl le_rfl
    (fun t ht => (h₁ t ⟨ht.1.le,ht.2.le⟩).2)
    (show N T ≤ L T+e by rw [hl.peak,hn.peak]; exact (h₁ _ ⟨hT,le_rfl⟩).2)
  rw [abs_le]
  constructor <;> linarith

theorem Lower.rescale (hl : Lower μ T P L) (hμ : 0 < μ) (hT : 0 < T) :
    Lower 1 1 (fun t => P (T*t) / Real.sqrt (μ*T)) (fun t => L (T*t) / Real.sqrt (μ*T)) := by
  have hr := Real.sqrt_pos.mpr (mul_pos hμ hT)
  have he := Real.sq_sqrt (mul_pos hμ hT).le
  refine ⟨?_,by simp [hl.peak],?_,?_⟩
  · apply (hl.cont.comp (continuousOn_const.mul continuousOn_id) ?_).div_const
    intro t ht
    exact ⟨mul_nonneg hT.le ht.1, mul_le_of_le_one_right hT.le ht.2⟩
  · intro t ht
    exact div_lt_div_of_pos_right (hl.below _ ⟨mul_nonneg hT.le ht.1,
      by nlinarith [ht.2]⟩) hr
  · intro t ht
    have hz : T*t ∈ Ioo 0 T := ⟨mul_pos hT ht.1,by nlinarith [ht.2]⟩
    have hne := (sub_pos.mpr (hl.below (T*t) ⟨hz.1.le,hz.2⟩)).ne'
    refine (((hl.deriv _ hz).comp t ((hasDerivAt_id t).const_mul T)).div_const
      (Real.sqrt (μ*T))).congr_deriv ?_
    rw [← sub_div]
    field_simp
    nlinarith

namespace Tuning

def lower (μ T : ℝ) (P : ℝ → ℝ) : ℝ → ℝ := Classical.epsilon (Lower μ T P)
def upper (μ T : ℝ) (P : ℝ → ℝ) : ℝ → ℝ := Classical.epsilon (Upper μ T P)

theorem low (hc : ContDiff ℝ 2 P) (hμ : 0 < μ) (hT : 0 < T) :
    Lower μ T P (lower μ T P) :=
  Classical.epsilon_spec (lower_exists μ T P hc hμ hT)

theorem up (hc : ContDiff ℝ 2 P) (hμ : 0 < μ) (hT : 0 < T) :
    Upper μ T P (upper μ T P) :=
  Classical.epsilon_spec (upper_exists μ T P hc hμ hT)

variable {X : Type*} [TopologicalSpace X]

theorem close_uniform {p : X → ℝ → ℝ} (hc : Continuous (Function.uncurry p))
    (a b : ℝ) (x : X) {e : ℝ} (he : 0 < e) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, |p y t-p x t| < e := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have h : Continuous (fun z : X × ℝ => |p z.1 z.2-p x z.2|) := by
    exact (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).abs
  exact h.continuousAt.eventually_lt continuousAt_const (by simpa using he)

theorem low_cont {p : X → ℝ → ℝ} {u : X → ℝ → ℝ} {T : X → ℝ} (hμ : 0 < μ)
    (hc : Continuous (Function.uncurry p)) (hT : Continuous T)
    (hu : ∀ x, 0 < T x → Lower μ (T x) (p x) (u x))
    {x : X} (ht : 0 < T x) : ContinuousAt (fun y => u y 0) x := by
  let k := fun y => Real.sqrt (μ * max (T x/2) (T y))
  have hk : Continuous k := by unfold k; fun_prop
  have hkpos (y : X) : 0 < k y := Real.sqrt_pos.mpr
    (mul_pos hμ ((half_pos ht).trans_le (le_max_left _ _)))
  let P := fun y t => p y (T y*t) / k y
  let U := fun y t => u y (T y*t) / k y
  have hP : Continuous (Function.uncurry P) :=
    (hc.comp (continuous_fst.prodMk ((hT.comp continuous_fst).mul continuous_snd))).div
      (hk.comp continuous_fst) (fun z => (hkpos z.1).ne')
  have hgood (y : X) (hy : T x/2 < T y) : Lower 1 1 (P y) (U y) := by
    have ht' : 0 < T y := (half_pos ht).trans hy
    simpa only [P,U,k,max_eq_right hy.le] using (hu y ht').rescale hμ ht'
  have hcx : ContinuousAt (fun y => U y 0) x := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hh : T x/2 < T x := half_lt_self ht
    filter_upwards [continuousAt_const.eventually_lt hT.continuousAt hh,
      close_uniform hP 0 1 x (half_pos he)] with y hy hE
    rw [Real.dist_eq]
    exact ((hgood y hy).close (hgood x hh) zero_lt_one zero_le_one
      (fun t ht' => (hE t ht').le)).trans_lt (half_lt_self he)
  have he : (fun y => u y 0) = (fun y => U y 0 * k y) := by
    funext y
    simp [U,(hkpos y).ne']
  rw [he]
  exact hcx.mul hk.continuousAt

end Tuning
end Thirteen.Classic
