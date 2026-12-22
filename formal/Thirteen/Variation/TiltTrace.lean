module

public import Thirteen.Variation.Det
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Variation
open Set Filter Topology Sextic

/-- A strip of Liénard trajectories, analytic along the reference arc. -/
structure TiltStrip (j : ℕ) (f : Polynomial ℝ) (X Y : ℝ × ℝ → ℝ) (param : ℝ → ℝ) (T : ℝ) : Prop where
  x : ∀ t ∈ Icc 0 T, ContDiffAt ℝ ⊤ X (0,t)
  y : ∀ t ∈ Icc 0 T, ContDiffAt ℝ ⊤ Y (0,t)
  dx : ∀ t ∈ Icc 0 T, (fun u => vertical X (u,t)) =ᶠ[𝓝 0]
     (fun u => Y (u,t) - f.eval (X (u,t)) - param u * X (u,t)^j)
  dy : ∀ t ∈ Icc 0 T, (fun u => vertical Y (u,t)) =ᶠ[𝓝 0] (fun u => -X (u,t))

theorem TiltStrip.slope {j : ℕ} (hj : Odd j) {f : Polynomial ℝ} {X Y : ℝ × ℝ → ℝ} {param : ℝ → ℝ} {T c d : ℝ}
    (h : TiltStrip j f X Y param T) (hf : f.eval 0 = 0) (hT : 0 < T)
    (hx₀ : X (0,0) = 0) (hx₁ : X (0,T) = 0)
    (hy₀ : Y (0,0) < 0) (hy₁ : Y (0,T) < 0)
    (hp : HasDerivAt param c 0) (hi : HasDerivAt (fun u => Y (u,0)) d 0)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hpos : 0 < c ∨ 0 < d) :
    0 < horizontal Y (0,T) := by
  let x := fun t => X (0,t)
  let v := fun t => Y (0,t) - f.eval (X (0,t)) - param 0 * X (0,t)^j
  let k := fun t => f.derivative.eval (X (0,t)) + param 0 * j * X (0,t)^(j-1)
  let u := fun t => horizontal X (0,t)
  let y := fun t => horizontal Y (0,t)
  have hne : j ≠ 0 := by obtain ⟨n,hn⟩ := hj; omega
  have hv₀ : v 0 < 0 := by simpa [v,hx₀,hf,hne] using hy₀
  have hv₁ : v T < 0 := by simpa [v,hx₁,hf,hne] using hy₁
  have hd' : y 0 = d := (slice_x (h.y 0 ⟨le_rfl,hT.le⟩)).unique hi
  have dx (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt x (v t) t :=
    (slice_y (h.x t ht)).congr_deriv (h.dx t ht).eq_of_nhds
  have dy (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun t => Y (0,t)) (-x t) t :=
    (slice_y (h.y t ht)).congr_deriv (h.dy t ht).eq_of_nhds
  have hk : ContinuousOn k (Icc 0 T) := by
    intro t ht
    exact (((f.derivative.hasDerivAt _).continuousAt.comp (dx t ht).continuousAt).add
      (continuousAt_const.mul ((dx t ht).continuousAt.pow _))).continuousWithinAt
  refine determinant (x := x) (v := v) (u := u) (y := y) (k := k) (g := fun r => r^j)
    hT hx₀ hx₁ hv₀ hv₁ hc (by rwa [hd']) (by rwa [hd']) (by
      intro r hr
      have he : Even (j+1) := hj.add_one
      simpa only [pow_succ,mul_comm] using he.pow_pos hr)
    hk dx ?_ ?_ ?_
  · intro t ht
    have d₁ := (f.hasDerivAt (x t)).comp t (dx t ht)
    refine (((dy t ht).sub d₁).sub (((dx t ht).pow j).const_mul (param 0))).congr_deriv ?_
    unfold k x
    ring
  · intro t ht
    apply mixed (h.x t ht) (h.dx t ht)
    have dx' := slice_x (h.x t ht)
    have d₁ := (f.hasDerivAt (X (0,t))).comp 0 dx'
    refine (((slice_x (h.y t ht)).sub d₁).sub (hp.mul (dx'.pow j))).congr_deriv ?_
    unfold k x u y
    rw [Pi.pow_apply]
    ring
  · intro t ht
    exact mixed (h.y t ht) (h.dy t ht) (slice_x (h.x t ht)).neg

end Thirteen.Classic.Variation


