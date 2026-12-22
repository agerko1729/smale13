module

public import Sextic.LocalBranch
public import Sextic.Phase

@[expose] public section

/-! The simple upper-half-plane branch of the scaled equation (2). -/

noncomputable section

open Set Filter Topology

namespace Sextic

theorem slice_C1CloseOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {f : ℝ → ℝ} {p : X} {s : Set ℝ} (hs : IsCompact s)
    (hG : ∀ θ ∈ s, ContDiffAt ℝ ⊤ G (p, θ))
    (heq : ∀ θ ∈ s, (fun t => G (p, t)) =ᶠ[𝓝 θ] f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in 𝓝 p, C1CloseOn s f (fun t => G (q, t)) ε := by
  apply hs.eventually_forall_of_forall_eventually
  intro θ hθ
  have hc := hG θ hθ
  have heq' := heq θ hθ
  have hcmp : ContinuousAt (fun z : X × ℝ => (p, z.2)) (p, θ) :=
    continuousAt_const.prodMk continuousAt_snd
  have h₀ := (hc.continuousAt.sub (hc.continuousAt.comp_of_eq hcmp rfl)).abs
  have hd := (vertical_contDiffAt hc).continuousAt
  have h₁ := (hd.sub (hd.comp_of_eq hcmp rfl)).abs
  have hv : ∀ᶠ z : X × ℝ in 𝓝 (p, θ), |G z - G (p, z.2)| < ε :=
    h₀.eventually_lt continuousAt_const (by simpa using he)
  have hw : ∀ᶠ z : X × ℝ in 𝓝 (p, θ), |vertical G z - vertical G (p, z.2)| < ε :=
    h₁.eventually_lt continuousAt_const (by simpa using he)
  have hzz : ∀ᶠ y in 𝓝 θ, (fun t => G (p, t)) =ᶠ[𝓝 y] f :=
    eventually_eventually_nhds.mpr heq'
  have hz : ∀ᶠ z : X × ℝ in 𝓝 (p, θ), (fun t => G (p, t)) =ᶠ[𝓝 z.2] f :=
    (continuous_snd.tendsto (p, θ)).eventually hzz
  filter_upwards [hv, hw, hz] with z hv hw hz
  rw [← hz.self_of_nhds, ← hz.deriv_eq]
  exact ⟨hv, hw⟩

def unitPhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem unitPhase_ne_zero (θ : ℝ) : unitPhase θ ≠ 0 := Complex.exp_ne_zero _

def pairLimit (u : ℂ) : ℂ := u⁻¹ + u

def pairLevel (θ : ℝ) : ℂ := ↑(2 * Real.cos θ)

theorem unitPhase_continuous : Continuous unitPhase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem unitPhase_im_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < (unitPhase θ).im := by
  rw [unitPhase, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_mem_Ioo hθ

theorem pairLimit_unitPhase (θ : ℝ) : pairLimit (unitPhase θ) = pairLevel θ := by
  have hneg : (unitPhase θ)⁻¹ = unitPhase (-θ) := by
    simp [unitPhase, Complex.exp_neg]
  rw [pairLimit, hneg]
  apply Complex.ext
  · simp only [unitPhase, pairLevel, Complex.add_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Real.cos_neg]
    ring
  · simp only [unitPhase, pairLevel, Complex.add_im, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, Real.sin_neg, neg_add_cancel]

theorem pairLimit_deriv {u : ℂ} (hu : u ≠ 0) : deriv pairLimit u = 1 - (u ^ 2)⁻¹ := by
  have hd := ((hasDerivAt_inv hu).add (hasDerivAt_id' u)).deriv
  change deriv pairLimit u = _ at hd
  rw [hd]
  ring

theorem pairLimit_simple {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv pairLimit (unitPhase θ) ≠ 0 := by
  rw [pairLimit_deriv (unitPhase_ne_zero θ)]
  intro hz
  have hs : unitPhase θ ^ 2 = 1 := by
    simpa using congrArg Inv.inv (sub_eq_zero.mp hz).symm
  have hp := unitPhase_im_pos hθ
  rcases sq_eq_one_iff.mp hs with h | h <;> simp [h] at hp

theorem pairLimit_profile (K : ℕ) (θ : ℝ) :
    -2 * (unitPhase θ ^ (K + 1) * deriv pairLimit (unitPhase θ)).re = phaseProfile K θ := by
  rw [pairLimit_deriv (unitPhase_ne_zero θ), unitPhase, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_neg, ← phase_identity]
  push_cast
  ring_nf

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {F : X × ℂ → ℂ} {p : X} {θ : ℝ}

def pairProfile (K : ℕ) (F : X × ℂ → ℂ) (w : X × ℝ → ℂ) (q : X × ℝ) : ℝ :=
  -2 * (w q ^ (K + 1) * vertical F (q.1, w q)).re

/-- Local upper branch for an analytic family extending the limiting map
`u ↦ u⁻¹ + u`. Both the branch and its normalized trace are analytic at
the limiting parameter. -/
theorem pair_branch (K : ℕ) (hθ : θ ∈ Ioo 0 Real.pi)
    (hF : ContDiffAt ℂ ⊤ F (p, unitPhase θ))
    (hlim : (fun u => F (p, u)) =ᶠ[𝓝 (unitPhase θ)] pairLimit) :
    ∃ w : X × ℝ → ℂ,
      ContDiffAt ℝ ⊤ w (p, θ) ∧ ContDiffAt ℝ ⊤ (pairProfile K F w) (p, θ) ∧
      ((fun t => w (p, t)) =ᶠ[𝓝 θ] unitPhase) ∧
      ((fun t => pairProfile K F w (p, t)) =ᶠ[𝓝 θ] phaseProfile K) ∧
      (∀ᶠ q in 𝓝 (p, θ), 0 < (w q).im ∧ F (q.1, w q) = pairLevel q.2 ∧
        vertical F (q.1, w q) ≠ 0) := by
  have hval : F (p, unitPhase θ) = pairLevel θ :=
    hlim.self_of_nhds.trans (pairLimit_unitPhase θ)
  have hder : vertical F (p, unitPhase θ) ≠ 0 :=
    hlim.deriv_eq.trans_ne (pairLimit_simple hθ)
  obtain ⟨H, hH, he, hright, hleft⟩ := local_branch hF hder
  simp only [hval] at hH he hright
  let t : X × ℝ → X × ℂ := fun q => (q.1, pairLevel q.2)
  have ht : ContDiff ℝ ⊤ t := contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)))
  let w := H ∘ t
  have hw : ContDiffAt ℝ ⊤ w (p, θ) := (hH.restrict_scalars ℝ).comp (p, θ) ht.contDiffAt
  have hw0 : w (p, θ) = unitPhase θ := he
  have hpair : ContDiffAt ℝ ⊤ (fun q : X × ℝ => (q.1, w q)) (p, θ) :=
    contDiffAt_fst.prodMk hw
  have hv : ContDiffAt ℝ ⊤ (vertical F) (p, w (p, θ)) := by
    rw [hw0]
    exact (vertical_contDiffAt hF).restrict_scalars ℝ
  have hv' : ContDiffAt ℝ ⊤ (fun q : X × ℝ => vertical F (q.1, w q)) (p, θ) :=
    hv.comp (f := fun q : X × ℝ => (q.1, w q)) (p, θ) hpair
  have hh := Complex.reCLM.contDiff.contDiffAt.comp (p, θ) ((hw.pow (K + 1)).mul hv')
  have hprof : ContDiffAt ℝ ⊤ (pairProfile K F w) (p, θ) := contDiffAt_const.mul hh
  have hlim' : ∀ᶠ u in 𝓝 (unitPhase θ), (fun v => F (p, v)) =ᶠ[𝓝 u] pairLimit :=
    eventually_eventually_nhds.mpr hlim
  have hwlim : (fun s => w (p, s)) =ᶠ[𝓝 θ] unitPhase := by
    have hd : Tendsto (fun s => (p, unitPhase s)) (𝓝 θ) (𝓝 (p, unitPhase θ)) :=
      (continuous_const.prodMk unitPhase_continuous).tendsto θ
    filter_upwards [hd.eventually hleft, (unitPhase_continuous.tendsto θ).eventually hlim]
        with s h₁ h₂
    change H (p, F (p, unitPhase s)) = unitPhase s at h₁
    change F (p, unitPhase s) = pairLimit (unitPhase s) at h₂
    rwa [h₂, pairLimit_unitPhase] at h₁
  refine ⟨w, hw, hprof, hwlim, ?_, ?_⟩
  · filter_upwards [hwlim, (unitPhase_continuous.tendsto θ).eventually hlim'] with s h₁ h₂
    change w (p, s) = unitPhase s at h₁
    change -2 * (w (p, s) ^ (K + 1) * deriv (fun v => F (p, v)) (w (p, s))).re = _
    rw [h₁, h₂.deriv_eq, pairLimit_profile]
  · have him : ∀ᶠ q in 𝓝 (p, θ), 0 < (w q).im :=
      continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp hw.continuousAt)
        (show 0 < (w (p, θ)).im by rw [hw0]; exact unitPhase_im_pos hθ)
    exact him.and ((ht.continuous.tendsto (p, θ)).eventually hright)

end Sextic
