module

public import Sextic.PairBranch
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Extracting first variations uniformly, including derivatives with
respect to the entering label. Width is held fixed at zero in this step. -/
noncomputable section
open Filter Set Topology
namespace Sextic

def horizontal (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ F p (1,0)
variable {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {x : ℝ}

theorem horizontal_eq (h : DifferentiableAt ℝ F p) :
    horizontal F p = deriv (fun t => F (t,p.2)) p.1 :=
  (h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))).deriv.symm

theorem horizontal_smooth (h : ContDiffAt ℝ ⊤ F p) :
    ContDiffAt ℝ ⊤ (horizontal F) p :=
  (h.fderiv_right le_top).clm_apply contDiffAt_const

lemma mixed_partials (h : ContDiffAt ℝ ⊤ F p) :
    vertical (horizontal F) p = horizontal (vertical F) p := by
  have hd := (h.fderiv_right (m := ⊤) le_top).differentiableAt (by simp)
  have he : vertical F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (0,1) := by
    filter_upwards [h.eventually (by simp)] with q hq
    exact vertical_eq (hq.differentiableAt (by simp))
  have hcalc (a b : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ F q a) p b = fderiv ℝ (fderiv ℝ F) p b a := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [vertical_eq ((horizontal_smooth h).differentiableAt (by simp))]
  unfold horizontal
  rw [he.fderiv_eq,hcalc,hcalc]
  exact (h.isSymmSndFDerivAt le_top).eq (0,1) (1,0)

def firstQuotient (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.1 = 0 then horizontal F p else (F p - F ((0:ℝ),p.2))/p.1

theorem quotientAt_zero (h : ContDiffAt ℝ ⊤ F (0,x)) :
    ContinuousAt (firstQuotient F) (0,x) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p,((0:ℝ),p.2))) (0,x) :=
    continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_snd)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have ht := (h.hasStrictFDerivAt (by simp)).isLittleO.bound (half_pos hδ)
  have hh := Metric.tendsto_nhds.mp (horizontal_smooth h).continuousAt.tendsto δ hδ
  filter_upwards [hc.tendsto.eventually ht,hh] with q hq he
  rw [firstQuotient,firstQuotient, ite_eq_left (show ((0,x):ℝ×ℝ).1 = 0 from rfl)]
  split
  · exact he
  next hne =>
    have hp : q - (0,q.2) = q.1 • ((1,0):ℝ×ℝ) := by ext <;> simp
    change ‖F q - F (0,q.2) - fderiv ℝ F (0,x) (q - (0,q.2))‖ ≤ δ/2 * ‖q-(0,q.2)‖ at hq
    rw [hp, map_smul,smul_eq_mul,norm_smul] at hq
    have hnorm : ‖((1,0):ℝ×ℝ)‖ = 1 := by simp
    simp only [hnorm,mul_one,Real.norm_eq_abs] at hq
    have hid : (F q - F (0,q.2))/q.1 - horizontal F (0,x) =
        (F q - F (0,q.2) - q.1 * horizontal F (0,x))/q.1 := by field_simp
    rw [Real.dist_eq,hid,abs_div]
    exact ((div_le_iff₀ (abs_pos.mpr hne)).mpr hq).trans_lt (half_lt_self hδ)

theorem quotient_vertical (h : ContDiffAt ℝ ⊤ F (0,x)) :
    vertical (firstQuotient F) =ᶠ[𝓝 (0,x)] firstQuotient (vertical F) := by
  have ht : ContinuousAt (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (0,x) :=
    continuousAt_const.prodMk continuousAt_snd
  have hh := h.eventually (by simp)
  filter_upwards [hh,ht.tendsto.eventually hh] with q hq h₀
  rcases q with ⟨t,s⟩
  by_cases he : t = 0
  · subst t
    simpa only [vertical,firstQuotient,ite_true,eq_self] using mixed_partials hq
  have hds (z : ℝ) (hz : ContDiffAt ℝ ⊤ F (z,s)) :
      HasDerivAt (fun y => F (z,y)) (vertical F (z,s)) s :=
    ((hz.differentiableAt (by simp)).comp s
      ((differentiableAt_const z).prodMk differentiableAt_id)).hasDerivAt
  have hd := (((hds _ hq).sub (hds 0 h₀)).div_const t).deriv
  simpa only [vertical,firstQuotient,he,ite_false,Pi.sub_apply] using hd

theorem quotient_deriv_at_zero (h : ContDiffAt ℝ ⊤ F (0,x)) :
    ContinuousAt (vertical (firstQuotient F)) (0,x) :=
  (quotientAt_zero (vertical_contDiffAt h)).congr_of_eventuallyEq (quotient_vertical h)

theorem slice_close {X : Type*} [TopologicalSpace X] {U : X × ℝ → ℝ}
    {p : X} {I : Set ℝ} (hI : IsCompact I)
    (h : ∀ t ∈ I, ContinuousAt U (p,t) ∧ ContinuousAt (fun q : X × ℝ =>
      deriv (fun s => U (q.1,s)) q.2) (p,t)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 p, C1CloseOn I (fun s => U (p,s)) (fun s => U (z,s)) δ := by
  apply hI.eventually_forall_of_forall_eventually
  intro t ht
  have aux (f : X × ℝ → ℝ) (hf : ContinuousAt f (p,t)) :
      ∀ᶠ q in 𝓝 (p,t), |f q - f (p,q.2)| < δ := by
    have hp : ContinuousAt (fun q : X × ℝ => (p,q.2)) (p,t) :=
      continuousAt_const.prodMk continuousAt_snd
    exact (hf.sub (hf.comp_of_eq hp rfl)).abs.eventually_lt continuousAt_const (by simpa using hδ)
  exact (aux _ (h t ht).1).and (aux _ (h t ht).2)
end Sextic
