module

public import Sextic.Nesting.Side

@[expose] public section

/-!
Short normal offsets of a periodic orbit avoid the orbit, uniformly
in the base point. Every point of its complement is connected by a
normal segment to one of the two offsets.
-/

open Hilbert16 Set Filter Topology
noncomputable section
namespace Sextic.Nesting

variable {V : Field} {C : Set Plane}

def perp (v : Plane) : Plane := ![-v 1, v 0]

lemma det_perp (v : Plane) : det₂ v (perp v) = Crossing.sq v := by
  simp [det₂,perp,Crossing.sq,Crossing.dot]

lemma offset_continuous (V : Field) (s : ℝ) :
    Continuous (fun p => p + s • perp (velocity V p)) := by
  have hv := (contDiff_velocity V).continuous
  have hw : Continuous perp := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0
  exact continuous_id.add ((hw.comp hv).const_smul s)

theorem short_offset (hc : PeriodicOrbit V C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, ∀ s : ℝ, |s| ≤ δ → s ≠ 0 →
        p + s • perp (velocity V p) ∉ C := by
  obtain ⟨L⟩ := level_exists hc
  let w := fun p => perp (velocity V p)
  have hw : Continuous w := by
    have hv := (contDiff_velocity V).continuous
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_apply 1).comp hv).neg
    · exact (continuous_apply 0).comp hv
  let f := fun z : (Plane × Plane) × ℝ => L.g (z.1.1 + z.2 • z.1.2)
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ p ∈ C, p ∈ C → s ≠ 0 → p + s • w p ∉ C := by
    apply hc.isCompact.eventually_forall_of_forall_eventually
    intro p hp
    let q := (p,w p)
    have hg : AnalyticAt ℝ f (q,0) := by
      have hh : AnalyticAt ℝ (fun z : (Plane × Plane) × ℝ => z.1.1 + z.2 • z.1.2) (q,0) :=
        (analyticAt_fst.comp analyticAt_fst).fun_add
        (analyticAt_snd.fun_smul (analyticAt_snd.comp analyticAt_fst))
      exact (L.an _ hp).comp_of_eq hh (by simp [q])
    have h0 : f (q,0) = 0 := by simpa [f,q] using (L.root _).mpr hp
    have hd : fderiv ℝ f (q,0) (0,1) ≠ 0 := by
      have h := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id 0))
      have hv : HasDerivAt (fun s : ℝ => p + s • w p) (w p) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (w p)).const_add p
      have ha := (L.an _ hp).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv
        (show p = p + (0:ℝ) • w p by simp)
      rw [h.unique ha, L.oriented _ hp,show w p = perp (velocity V p) from rfl,det_perp]
      exact mul_ne_zero L.kne (Crossing.sq_pos (hc.velocity_ne_zero hp)).ne'
    obtain ⟨ψ,_,_,_,hiff⟩ := Rotation.implicit_graph hg h0 hd
    have ht : Continuous (fun z : ℝ × Plane => ((z.2,w z.2),z.1)) :=
      (continuous_snd.prodMk (hw.comp continuous_snd)).prodMk continuous_fst
    have ht' : Continuous (fun z : ℝ × Plane => ((z.2,w z.2),(0:ℝ))) :=
      (continuous_snd.prodMk (hw.comp continuous_snd)).prodMk continuous_const
    filter_upwards [(ht.continuousAt (x := (0,p))).eventually hiff,
      (ht'.continuousAt (x := (0,p))).eventually hiff] with z hz h'z hm hn hit
    exact hn ((hz.mp ((L.root _).mpr hit)).trans (h'z.mp (by simpa [f] using (L.root _).mpr hm)).symm)
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R/2,half_pos hR,fun p hp s hs => hr ?_ p hp hp⟩
  simpa using hs.trans_lt (half_lt_self hR)

end Sextic.Nesting
