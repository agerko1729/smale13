module

public import Thirteen.Tuning.Action

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

/-- A two-dimensional intermediate value test. Strict horizontal order
makes the zero set of the first test a continuous graph. -/
theorem rectangle {U V : Knobs → ℝ} (hc : Continuous U) (hd : Continuous V)
    (hmono : ∀ r : ℝ, StrictMono (fun x => U (x,r)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ r ∈ Icc (-b) b, U (-a,r) < 0 ∧ 0 < U (a,r))
    (hy : ∀ r ∈ Icc (-a) a, V (r,-b) < 0 ∧ 0 < V (r,b)) :
    ∃ p ∈ (Icc (-a) a).prod (Icc (-b) b), U p = 0 ∧ V p = 0 := by
  let u := fun r => Classical.epsilon (fun x => x ∈ Icc (-a) a ∧ U (x,r) = 0)
  have hz (r : ℝ) (hr : r ∈ Icc (-b) b) : u r ∈ Icc (-a) a ∧ U (u r,r) = 0 := by
    obtain ⟨h₁,h₂⟩ := hx r hr
    have h : Continuous (fun x : ℝ => U (x,r)) := hc.comp (continuous_id.prodMk continuous_const)
    exact Classical.epsilon_spec (intermediate_value_Icc (by linarith : -a ≤ a)
      h.continuousOn ⟨h₁.le,h₂.le⟩)
  have hu : ContinuousOn u (Icc (-b) b) := by
    intro r hr
    apply tendsto_order.mpr
    have hd' (x : ℝ) : Continuous (fun y : ℝ => U (x,y)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    constructor
    · intro x h
      have hi : U (x,r) < 0 := lt_of_lt_of_eq (hmono r h) (hz r hr).2
      filter_upwards [self_mem_nhdsWithin,((hd' x).continuousAt.continuousWithinAt.tendsto.eventually_lt_const hi)] with y hy hv
      exact (hmono y).lt_iff_lt.mp (lt_of_lt_of_eq hv (hz y hy).2.symm)
    · intro x h
      have hi : 0 < U (x,r) := lt_of_eq_of_lt (hz r hr).2.symm (hmono r h)
      filter_upwards [self_mem_nhdsWithin,((hd' x).continuousAt.continuousWithinAt.tendsto.eventually_const_lt hi)] with y hy hv
      exact (hmono y).lt_iff_lt.mp (lt_of_eq_of_lt (hz y hy).2 hv)
  have hv : ContinuousOn (fun r => V (u r,r)) (Icc (-b) b) :=
    hd.comp_continuousOn (hu.prodMk continuousOn_id)
  have hb' : -b ≤ b := by linarith
  have h₁ := (hy _ (hz (-b) ⟨le_rfl,hb'⟩).1).1
  have h₂ := (hy _ (hz b ⟨hb',le_rfl⟩).1).2
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb' hv ⟨h₁.le,h₂.le⟩
  exact ⟨(u r,r),⟨(hz r hr).1,hr⟩,(hz r hr).2,he⟩

def incoming (y : Knobs) := 𝓝[{p : Param | 0 < p.1}] (0,y)

theorem incoming_path (y : Knobs) : Path (incoming y) id y :=
  ⟨tendsto_id.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩

theorem horizontal {P : Param → Prop} {x b : ℝ}
    (ht : ∀ y ∈ Icc (-b) b, ∀ᶠ q in incoming (x,y), P q) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ Icc (-b) b, P (h,(x,y)) := by
  have hc : Continuous (fun u : ℝ × ℝ => (u.1,(x,u.2))) := by fun_prop
  have H : ∀ᶠ h : ℝ in 𝓝 0, ∀ y ∈ Icc (-b) b, 0 < h → P (h,(x,y)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hz : ∀ᶠ z : Param in 𝓝 (0,(x,y)), 0 < z.1 → P z := eventually_nhdsWithin_iff.mp (ht y hy)
    exact (hc.tendsto (0,y)).eventually hz
  filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with h hh hH y hy
  exact hH y hy hh

theorem vertical {P : Param → Prop} {y : ℝ}
    (ht : ∀ᶠ q in incoming (0,y), P q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-a) a, P (h,(x,y)) := by
  obtain ⟨e,he,H⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  refine ⟨e/2,half_pos he,?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds]
    with h hh hH x hx
  apply H (y := (h,(x,y))) _ hh
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,sub_self,abs_zero,max_lt_iff]
  have hh' : 0 < h := hh
  rw [abs_lt,abs_lt]
  constructor
  · constructor <;> linarith
  · exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,he⟩

end Thirteen.Classic.Tuning
