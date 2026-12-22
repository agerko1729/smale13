module

public import Thirteen.Variation.TiltTrace
public import Thirteen.Nest.Tilts
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Thirteen.Nest.Representation

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Variation
open Set Filter Topology Sextic Sextic.Degree Hilbert16 Hilbert16.Continuation

private theorem smoothPoint : ContDiff ℝ ⊤ point := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id

/-- A path in the parameter and section ordinate with positive tangent
coordinates has positive derivative at every transverse negative-ray return. -/
theorem tiltDirection {j : ℕ} (hj : Odd j) {f : Polynomial ℝ} (hf : f.eval 0 = 0)
    {p r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (tilting f j p) 0 r s T z)
    {l w : ℝ → ℝ} {c d : ℝ} (hl : ContDiff ℝ ⊤ l) (hw : ContDiff ℝ ⊤ w)
    (hl₀ : l 0 = p) (hw₀ : w 0 = r) (hl' : HasDerivAt l c 0) (hw' : HasDerivAt w d 0)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hpos : 0 < c ∨ 0 < d) :
    0 < deriv (fun u => tiltedRet f j (l u) (w u)) 0 := by
  obtain ⟨F,H,hF,hH,hcH,hRet⟩ := near_return (tilt_local f j) h
  let q := fun u => (point (w u),l u)
  let τ := fun u => H (l u,w u)
  let Z := fun (i : Fin 2) (v : ℝ × ℝ) => F (q v.1,v.2) i
  have he : q 0 = (point r,p) := by simp [q,hw₀,hl₀]
  have hq : ContDiff ℝ ⊤ q := (smoothPoint.comp hw).prodMk hl
  have hqs : Tendsto q (𝓝 0) (𝓝 (point r,p)) := he ▸ hq.continuous.tendsto 0
  have hpair : Tendsto (fun u => (l u,w u)) (𝓝 0) (𝓝 (p,r)) := by
    simpa [hl₀,hw₀] using (hl.prodMk hw).continuous.tendsto 0
  have hτ : DifferentiableAt ℝ τ 0 := by
    rw [←hl₀,←hw₀] at hcH
    exact (hcH.comp 0 (hl.prodMk hw).contDiffAt).differentiableAt (by simp)
  have hτ₀ : τ 0 = T := by simp [τ,hl₀,hw₀,hH]
  have hZ (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ ⊤ (Z i) (0,t) := by
    have hF' := (hF.2 t ht).1.contDiffAt (n := ⊤)
    rw [←he] at hF'
    have hC : ContDiff ℝ ⊤ (fun u : ℝ × ℝ => (q u.1,u.2)) :=
      (hq.comp contDiff_fst).prodMk contDiff_snd
    exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).contDiffAt.comp _
      (hF'.comp (0,t) hC.contDiffAt)
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᶠ u : ℝ in 𝓝 0,
      vertical (Z 0) (u,t) = Z 1 (u,t)-f.eval (Z 0 (u,t))-l u*Z 0 (u,t)^j ∧
      vertical (Z 1) (u,t) = -Z 0 (u,t) := by
    have hu := (hqs.prodMk_nhds (tendsto_const_nhds (x := t))).eventually (hF.2 t ht).2
    filter_upwards [hu] with u hu
    have hode : HasDerivAt (fun t => F (q u,t))
        (velocity (tilting f j (l u)) (F (q u,t))) t := hu
    rw [tilting_eval] at hode
    exact ⟨(hasDerivAt_pi.mp hode 0).deriv,(hasDerivAt_pi.mp hode 1).deriv⟩
  have hstrip : TiltStrip j f (Z 0) (Z 1) l T :=
    ⟨hZ 0,hZ 1,fun t ht => (heq t ht).mono (fun _ h' => h'.1),
      fun t ht => (heq t ht).mono (fun _ h' => h'.2)⟩
  have hin : ∀ᶠ u in 𝓝 0, F (q u,0) = point (w u) := hqs.eventually hF.1
  have hout : ∀ᶠ u in 𝓝 0, F (q u,τ u) = point (tiltedRet f j (l u) (w u)) := hpair.eventually hRet
  have hin' : F (q 0,0) = point r := by simpa [hw₀] using hin.self_of_nhds
  have hout' : F (q 0,T) = point s := by
    simpa [hτ₀,hl₀,hw₀,tiltedRet,returnMap_eq h.toHit] using hout.self_of_nhds
  have hx₀ : Z 0 (0,0) = 0 := congrFun hin' 0
  have hx₁ : Z 0 (0,T) = 0 := congrFun hout' 0
  have hy₀ : Z 1 (0,0) = r := congrFun hin' 1
  have hy₁ : Z 1 (0,T) = s := congrFun hout' 1
  have hwi : (fun u => Z 1 (u,0)) =ᶠ[𝓝 0] w := hin.mono (fun _ h' => congrFun h' 1)
  have hsign := hstrip.slope hj hf h.positive hx₀ hx₁ (hy₀.trans_lt h.incoming)
    (hy₁.trans_lt h.outgoing) hl' (hw'.congr_of_eventuallyEq hwi) hc hd hpos
  have ht : T ∈ Icc 0 T := ⟨h.positive.le,le_rfl⟩
  have hz : vertical (Z 1) (0,T) = 0 := by rw [(heq T ht).self_of_nhds.2,hx₁,neg_zero]
  have hre : (fun u => tiltedRet f j (l u) (w u)) =ᶠ[𝓝 0] fun u => Z 1 (u,τ u) :=
    hout.mono (fun _ h' => (congrFun h' 1).symm)
  rw [hre.deriv_eq,(end_derivative (hZ 1 T ht) hτ hτ₀ hz).deriv]
  exact hsign

end Thirteen.Classic.Variation


namespace Thirteen.Classic
open Hilbert16 Sextic.Degree

/-- The return increases strictly with the initial ordinate and with
the added odd coefficient, in the negative-ray coordinates. -/
theorem tilt_slopes {j : ℕ} (hj : Odd j) {f : Polynomial ℝ} (hf : f.eval 0 = 0)
    {p r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (tilting f j p) 0 r s T z) :
    0 < deriv (tiltedRet f j p) r ∧ 0 < deriv (fun w => tiltedRet f j w r) p := by
  have hd (x : ℝ) : HasDerivAt (fun u => x+u) 1 0 := (hasDerivAt_id' 0).const_add x
  constructor
  · have H := Variation.tiltDirection hj hf h (l := fun _ => p) (w := fun u => r+u)
      contDiff_const (contDiff_const.add contDiff_id) rfl (add_zero r)
      (hasDerivAt_const _ _) (hd r) le_rfl zero_le_one (Or.inr zero_lt_one)
    rwa [deriv_comp_const_add,add_zero] at H
  · have H := Variation.tiltDirection hj hf h (l := fun u => p+u) (w := fun _ => r)
      (contDiff_const.add contDiff_id) contDiff_const (add_zero p) rfl
      (hd p) (hasDerivAt_const _ _) zero_le_one le_rfl (Or.inl zero_lt_one)
    rwa [deriv_comp_const_add (fun w => tiltedRet f j w r) p 0,add_zero] at H

theorem cubic_slopes {f : Polynomial ℝ} (hf : f.eval 0 = 0)
    {p r s T : ℝ} {z : ℝ → Plane} (h : StrictHit (tilting f 3 p) 0 r s T z) :
    0 < deriv (tiltedRet f 3 p) r ∧ 0 < deriv (fun w => tiltedRet f 3 w r) p :=
  tilt_slopes (by decide) hf h

#print axioms cubic_slopes

end Thirteen.Classic


