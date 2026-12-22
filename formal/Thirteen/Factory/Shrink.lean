module

public import Thirteen.Factory.Board
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {m n : ℕ}

/-- Away from the turning point the two tilts preserve the sign of
the background, uniformly for parameters near zero. -/
def adjust (m n : ℕ) (s : Bool) (y : Knobs) (t : ℝ) :=
  1 + sign s*(y.1+y.2*(t-1)^2)*xp 5 t*(7-5*t)*background m n t

theorem bare_eq (m n : ℕ) (s : Bool) (y : Knobs) (t : ℝ) :
    bare m n (sign s) y t = background m n t * adjust m n s y t := by
  unfold bare lever tilt adjust
  ring

theorem adjust_cont (m n : ℕ) (s : Bool) : Continuous (Function.uncurry (adjust m n s)) := by
  have hx := (xp_smooth (k := 5) (by decide)).continuous
  have hb := (smooth m n).continuous
  unfold Function.uncurry adjust
  fun_prop

def localTime (A c : ℝ) (z : Param × ℝ) : ℝ := A-c*z.1.1*z.2

theorem local_cont (A c : ℝ) : Continuous (localTime A c) := by unfold localTime; fun_prop

/-- A zero of sufficiently high order absorbs division by the height scale.
The expression has its actual continuous extension at h=0. -/
theorem shrink (m : ℕ) (A c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hz : f A = 0) :
    Continuous (fun z : Param × ℝ => f (localTime A c z)^power m / rho m z.1.1) := by
  have hc : Continuous (dslope f A) := continuousOn_univ.mp
    ((continuousOn_dslope univ_mem).mpr ⟨hf.continuous.continuousOn,hf.differentiable (by norm_num) A⟩)
  have hp (h : ℝ) : h^power m / rho m h = h^2 := by
    by_cases he : h = 0
    · simp [he,rho]
    unfold power rho
    rw [show 2*(m+3) = (2*m+4)+2 by omega,pow_add,mul_div_cancel_left₀ _ (pow_ne_zero _ he)]
  have he (z : Param × ℝ) : f (localTime A c z)^power m / rho m z.1.1 =
      z.1.1^2 * (-c*z.2*dslope f A (localTime A c z))^power m := by
    have ha := sub_smul_dslope f A (localTime A c z)
    rw [hz,sub_zero,smul_eq_mul] at ha
    rw [← ha,show localTime A c z - A = z.1.1*(-c*z.2) by unfold localTime; ring,
      mul_assoc,mul_pow,mul_div_right_comm,hp]
  simp_rw [he]
  have ht := local_cont A c
  fun_prop

theorem shrink_bare (m : ℕ) (i : Site n) (c : ℝ) :
    Continuous (fun z : Param × ℝ =>
      bare m n (sign i.1) z.1.2 (localTime (center i.2) c z) / rho m z.1.1) := by
  let f := fun t => ∏ j : Fin (n+1), (t-center j)
  have hf : ContDiff ℝ 2 f := contDiff_prod (fun _ _ => contDiff_id.sub contDiff_const)
  have hz : f (center i.2) = 0 := Finset.prod_eq_zero (Finset.mem_univ i.2) (sub_self _)
  have he (t : ℝ) : rootProduct m n t = f t ^ power m := Finset.prod_pow ..
  let t := localTime (center i.2) c
  have h (z : Param × ℝ) : bare m n (sign i.1) z.1.2 (t z) / rho m z.1.1 =
      (f (t z)^power m / rho m z.1.1) *
        ((t z-summit m n)/rootProduct m n (summit m n)) * adjust m n i.1 z.1.2 (t z) := by
    rw [bare_eq,background,he (t z)]
    ring
  change Continuous (fun z => bare m n (sign i.1) z.1.2 (t z) / rho m z.1.1)
  simp_rw [h]
  have ht := local_cont (center i.2) c
  exact ((shrink m _ c hf hz).mul ((ht.sub continuous_const).div_const _)).mul
    ((adjust_cont m n i.1).comp (continuous_fst.snd.prodMk ht))

theorem shrink_layer (K : Board m n) {i j : Site n} (hij : j ≠ i) (c : ℝ) :
    Continuous (fun z : Param × ℝ =>
      layer K i.1 j z.1.1 (localTime (center i.2) c z) / rho m z.1.1) := by
  let t := localTime (center i.2) c
  let f := fun t => spoke j i.1 t / spoke j j.1 (center j.2)
  have hf : ContDiff ℝ 2 f := (spoke_smooth j i.1).div_const _
  have hz : f (center i.2) = 0 := by simp [f,spoke_zero hij]
  have h (z : Param × ℝ) : layer K i.1 j z.1.1 (t z) / rho m z.1.1 =
      (f (t z)^power m / rho m z.1.1) *
        ((t z-summit m n)/(center j.2-summit m n))^2 *
        kernel m (K.entry j) (center j.2) z.1.1 (t z) := by
    unfold layer weight f
    ring
  change Continuous (fun z => layer K i.1 j z.1.1 (t z) / rho m z.1.1)
  simp_rw [h]
  have ht := local_cont (center i.2) c
  exact ((shrink m _ c hf hz).mul (((ht.sub continuous_const).div_const _).pow 2)).mul
    ((kernel_smooth m _ _).continuous.comp (continuous_fst.fst.prodMk ht))

end Wells

end Thirteen.Classic.Tuning
