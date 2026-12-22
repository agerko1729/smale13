module

public import Sextic.DegreeFiniteTime

@[expose] public section

/-! Concatenation and positive reparametrization of rational solution arcs. -/

noncomputable section
namespace Sextic.Degree
open Hilbert16 Set Filter Topology

def Away (cut : ℝ) (x : Plane) : Prop := x 0 ≠ 0 ∨ cut < x 1

def reference (a : Data) (x : Plane) : Plane := ![1 + x 1/(2*a.R), -gPrime a (x 0)]

def ReferenceLeg (a : Data) (cut : ℝ) (x y : Plane) : Prop :=
  ∃ T > 0, ∃ z : ℝ → Plane, z 0 = x ∧ z T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (reference a (z t)) t) ∧
    (∀ t ∈ Icc 0 T, z t 1 ≠ 0 ∧ z t 1 ≠ -2*a.R) ∧
    (∀ t ∈ Ioo 0 T, Away cut (z t))

def Leg (a : Data) (cut : ℝ) (x y : Plane) : Prop :=
  ∃ T > 0, ∃ z : ℝ → Plane, z 0 = x ∧ z T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (rational a (z t)) t) ∧
    (∀ t ∈ Ioo 0 T, Away cut (z t))

theorem Leg.hit {a : Data} {cut r s : ℝ} (h : Leg a cut (point r) (point s))
    (hr : r < cut) (hs : s < cut) (ht : rational a (point r) 0 ≠ 0)
    (ht' : rational a (point s) 0 ≠ 0) : ∃ T z, RationalHit a cut r s T z := by
  obtain ⟨T,hT,z,h₀,h₁,hd,ha⟩ := h
  exact ⟨T,z,hr,hs,ht,hT,h₀,h₁,hd,ht',ha⟩

theorem rational_continuous {a : Data} (ha : a.regular) : Continuous (rational a) := by
  have he : rational a = fun x => (MvPolynomial.eval x (denominator a))⁻¹ •
      velocity (clearedField a) x := by
    funext x
    rw [cleared_velocity ha, smul_smul, inv_mul_cancel₀ (denominator_pos ha x).ne', one_smul]
  rw [he]
  exact ((denominator a).continuous_eval.inv₀ (fun x => (denominator_pos ha x).ne')).smul
    (contDiff_velocity _).continuous

theorem Leg.join {a : Data} {cut : ℝ} {x y z : Plane} (h : Leg a cut x y)
    (k : Leg a cut y z) (hy : Away cut y) : Leg a cut x z := by
  obtain ⟨T,hT,f,h₀,h₁,hf,hf'⟩ := h
  obtain ⟨S,hS,g,h₂,h₃,hg,hg'⟩ := k
  let G := fun t => g (t-T)
  let F := fun t => if t ≤ T then f t else G t
  have hTG : G T = y := by simpa [G] using h₂
  have hTF : F T = y := by simpa [F] using h₁
  have hfG (t : ℝ) (ht : t ∈ Icc T (T+S)) : HasDerivAt G (rational a (G t)) t :=
    (hg (t-T) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t T
  refine ⟨T+S,add_pos hT hS,F,by simpa [F,hT.le] using h₀,
    by simpa [F,G,not_le.mpr (lt_add_of_pos_right T hS)] using h₃,?_,?_⟩
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · have he : F =ᶠ[𝓝 t] f := (gt_mem_nhds hl).mono fun _ hx => ite_eq_left hx.le
      rw [he.self_of_nhds]
      exact (hf t ⟨ht.1,hl.le⟩).congr_of_eventuallyEq he
    · rw [hTF]
      have he : EqOn F f (Iic t) := fun _ hx => ite_eq_left hx
      have he' : EqOn F G (Ici t) := by
        intro s hs
        change t ≤ s at hs
        rcases hs.eq_or_lt with rfl | hs
        · exact hTF.trans hTG.symm
        · exact ite_eq_right (not_le_of_gt hs)
      have l := (hf t ⟨hT.le,le_rfl⟩).hasDerivWithinAt.congr_of_mem he (le_refl t)
      have r := (hfG t ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem he' (le_refl t)
      rw [h₁] at l
      rw [hTG] at r
      apply (l.union r).hasDerivAt
      simp
    · have he : F =ᶠ[𝓝 t] G := (lt_mem_nhds hr).mono fun _ hx => ite_eq_right (not_le_of_gt hx)
      rw [he.self_of_nhds]
      exact (hfG t ⟨hr.le,ht.2⟩).congr_of_eventuallyEq he
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · simpa only [F, ite_eq_left hl.le] using hf' t ⟨ht.1,hl⟩
    · rwa [hTF]
    · simpa only [F, ite_eq_right (not_le_of_gt hr), G] using hg' (t-T) ⟨sub_pos.mpr hr,by linarith [ht.2]⟩

/-- Positive variable-speed arcs admit an increasing change of time. -/
theorem reparam_arc {v : Plane → Plane} {f : ℝ → Plane} {c : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hc : ContinuousOn c (Icc l r)) (hp : ∀ t ∈ Icc l r, 0 < c t)
    (hd : ∀ t ∈ Icc l r, HasDerivAt f (c t • v (f t)) t) :
    ∃ T > 0, ∃ e : ℝ ≃o ℝ, e 0 = l ∧ e T = r ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (f ∘ e) (v (f (e t))) t := by
  have hr : MapsTo (fun x => x+l) (Icc 0 (r-l)) (Icc l r) := by
    intro t ht
    change l ≤ t+l ∧ t+l ≤ r
    constructor <;> linarith [ht.1,ht.2]
  have hc' : ContinuousOn (fun x => c (x+l)) (Icc 0 (r-l)) :=
    hc.comp (continuousOn_id.add continuousOn_const) hr
  obtain ⟨e,he₀,heT,he⟩ := finite_clock (sub_pos.mpr hlr) hc' (fun t ht => hp _ (hr ht))
  have hz : e.symm 0 = 0 := by simpa [he₀] using e.symm_apply_apply 0
  let E := e.symm.trans (OrderIso.addRight l)
  refine ⟨e (r-l),heT,E,by simp [E,hz],by simp [E],?_⟩
  intro t ht
  have hu : e.symm t ∈ Icc 0 (r-l) := ⟨by simpa [hz] using e.symm.monotone ht.1,
    by simpa using e.symm.monotone ht.2⟩
  have hE : HasDerivAt E (c (E t))⁻¹ t := by
    have hd' := (he _ hu).add_const l
    rw [e.apply_symm_apply] at hd'
    exact hd'
  have hu' : E t ∈ Icc l r := hr hu
  simpa only [smul_smul, inv_mul_cancel₀ (hp _ hu').ne', one_smul] using (hd _ hu').scomp t hE

def energy (g : ℝ → ℝ) (R : ℝ) (x : Plane) : ℝ := g (x 0) + x 1 + x 1 ^ 2 / (4*R)

structure Section (g : ℝ → ℝ) (a : Data) (s : ℝ) (i : Fin 2) (X : ℝ → Plane) : Prop where
  smooth : ContDiffAt ℝ ⊤ X s
  fixed : ∀ᶠ t in 𝓝 s, X t i = X s i
  label : ∀ᶠ t in 𝓝 s, energy g a.R (X t) = t
  transverse : reference a (X s) i ≠ 0
  safe : Away (-2*a.R) (X s) ∨ (i=0 ∧ X s 0=0)

/-- Extend a closed arc with continuous one-sided velocity as an everywhere
differentiable function by integrating the clamped velocity. -/
theorem extend_arc {l r : ℝ} (hlr : l ≤ r) {f v : ℝ → Plane}
    (hf : ContinuousOn f (Icc l r)) (hv : ContinuousOn v (Icc l r))
    (hd : ∀ t ∈ Ioo l r, HasDerivAt f (v t) t) :
    ∃ z : ℝ → Plane, EqOn z f (Icc l r) ∧ ∀ t ∈ Icc l r, HasDerivAt z (v t) t := by
  let p := projIcc l r hlr
  let w := fun t => v (p t)
  have hw : Continuous w := hv.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (p t).property)
  have he : EqOn w v (Icc l r) := fun t ht =>
    congrArg (fun x : Icc l r => v x) (projIcc_of_mem hlr ht)
  let z := fun t => f l + ∫ s in l..t, w s
  refine ⟨z,?_,?_⟩
  · intro t ht
    have hd' (s : ℝ) (hs : s ∈ Ioo l t) : HasDerivAt f (w s) s := by
      rw [he ⟨hs.1.le,hs.2.le.trans ht.2⟩]
      exact hd s ⟨hs.1,hs.2.trans_le ht.2⟩
    unfold z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.mono (Icc_subset_Icc le_rfl ht.2)) hd' (hw.intervalIntegrable l t)]
    abel
  · intro t ht
    rw [← he ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable l t)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add _

theorem Leg.reparam {a : Data} (ha : a.regular) {cut l r : ℝ} (hlr : l < r)
    {f : ℝ → Plane} {c : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    (hc : ContinuousOn c (Icc l r)) (hp : ∀ t ∈ Icc l r, 0 < c t)
    (hd : ∀ t ∈ Ioo l r, HasDerivAt f (c t • rational a (f t)) t)
    (haway : ∀ t ∈ Ioo l r, Away cut (f t)) : Leg a cut (f l) (f r) := by
  have hvel : ContinuousOn (fun t => c t • rational a (f t)) (Icc l r) :=
    hc.smul ((rational_continuous ha).comp_continuousOn hf)
  obtain ⟨z,he,hd'⟩ := extend_arc hlr.le hf hvel hd
  have hz (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt z (c t • rational a (z t)) t := by
    rw [he ht]
    exact hd' t ht
  obtain ⟨T,hT,e,h₀,h₁,h⟩ := reparam_arc hlr hc hp hz
  refine ⟨T,hT,z ∘ e,?_,?_,h,?_⟩
  · rw [Function.comp_apply,h₀,he ⟨le_rfl,hlr.le⟩]
  · rw [Function.comp_apply,h₁,he ⟨hlr.le,le_rfl⟩]
  intro t ht
  have ht' : e t ∈ Ioo l r := ⟨h₀ ▸ e.strictMono ht.1,h₁ ▸ e.strictMono ht.2⟩
  rw [Function.comp_apply, he ⟨ht'.1.le,ht'.2.le⟩]
  exact haway _ ht'

theorem Leg.graph {a : Data} (ha : a.regular) {cut l r z₀ s : ℝ} (hlr : l < r)
    {t : ℝ → ℝ} (hc : ContinuousOn t (Icc l r))
    (hp : ∀ v ∈ Icc l r, 0 < s * rational a ![t v,z₀+s*v] 1)
    (hd : ∀ v ∈ Ioo l r, HasDerivAt t
      (s * (rational a ![t v,z₀+s*v] 0 / rational a ![t v,z₀+s*v] 1)) v)
    (haway : ∀ v ∈ Ioo l r, Away cut ![t v,z₀+s*v]) :
    Leg a cut ![t l,z₀+s*l] ![t r,z₀+s*r] := by
  let f := fun v => ![t v,z₀+s*v]
  let c := fun v => s / rational a (f v) 1
  have hf : ContinuousOn f (Icc l r) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hc
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hn (v : ℝ) (hv : v ∈ Icc l r) : rational a (f v) 1 ≠ 0 :=
    right_ne_zero_of_mul (hp v hv).ne'
  have hc' : ContinuousOn c (Icc l r) :=
    continuousOn_const.div ((continuous_apply 1).comp_continuousOn
      ((rational_continuous ha).comp_continuousOn hf)) hn
  have hp' (v : ℝ) (hv : v ∈ Icc l r) : 0 < c v := div_pos_iff.mpr (mul_pos_iff.mp (hp v hv))
  refine Leg.reparam ha hlr hf hc' hp' ?_ haway
  intro v hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt t (s / rational a (f v) 1 * rational a (f v) 0) v
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact hd v hv
  · change HasDerivAt (fun u => z₀ + s*u) (s / rational a (f v) 1 * rational a (f v) 1) v
    rw [div_mul_cancel₀ _ (hn v ⟨hv.1.le,hv.2.le⟩)]
    simpa using ((hasDerivAt_id' v).const_mul s).const_add z₀

end Sextic.Degree
