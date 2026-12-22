module

public import Thirteen.Pulse.Schedule
public import Thirteen.Pulse.Deviation
public import Thirteen.Pulse.Barrier
public import Thirteen.Pulse.Global

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology

variable (w : List Stage) (hw : 0 < w.length)

/-- Constants in this one-slot bound are independent of the pulse width. -/
theorem slot_bound (j : Fin w.length) {x y : ℝ} (hxy : (w.get j).Flight x y) :
    ∃ d A : ℝ, 0 < d ∧ ∀ n (f : ℝ → ℝ), Arc (schedule w hw n).speed f w.length →
      (|f j.val-x|+step n)*A ≤ d →
      |f (j.val+1)-y| ≤ (|f j.val-x|+step n)*A := by
  obtain ⟨γ,g0,g1,gf⟩ := hxy
  obtain ⟨d,H,hd,hH,hr⟩ := reg_near (w.get j)
    (fun t ht => (gf t ht).2.continuousAt.continuousWithinAt) (fun t ht => (gf t ht).1)
  obtain ⟨J,hJ,hj⟩ := leakage w hw j
  let K := J+H
  have hK : 0 ≤ K := add_nonneg hJ hH
  refine ⟨d, Real.exp ((2*K+1)*2), hd, ?_⟩
  intro n f hf hs
  let F := schedule w hw n
  let P := clock (freq w.length) ((step n)^2)
  let Q := rate (freq w.length) ((step n)^2)
  let D := fun t => f (j.val+t) - γ (P t)
  let E := fun t => F.speed (j.val+t) (f (j.val+t)) - (w.get j).vel (γ (P t)) * Q t
  have he := step_pos n
  have he' : 0 < (step n)^2 := pow_pos he _
  have hP (t : ℝ) : HasDerivAt P (Q t) t := clock_deriv he' t
  have hQ (t : ℝ) : 0 ≤ Q t := (rate_pos he' t).le
  have hI : MapsTo P (Icc 0 1) (Icc 0 1) := fun _ ht => clock_slot he' ht
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt D (E t) t := by
    have hi : (j.val:ℝ)+t ∈ Icc 0 (w.length:ℝ) := by
      have h : (j.val:ℝ)+1 ≤ w.length := by exact_mod_cast j.isLt
      constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) j.val]
    have h₁ := (hf _ hi).comp t ((hasDerivAt_id t).const_add (j.val:ℝ))
    have h₂ := (gf _ (hI ht)).2.comp t (hP t)
    rw [mul_one] at h₁
    exact h₁.sub h₂
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) (hx : |D t| ≤ d) :
      |E t| ≤ K*(1+Q t)*(step n+|D t|) := by
    let a := f (j.val+t)
    let z := γ (P t)
    have hp : step n ∈ Icc 0 1 := ⟨he.le, (step_le n).trans (by norm_num)⟩
    have h₁ : |F.regular j a - (w.get j).vel z| ≤ H*(step n+|D t|) :=
      hr _ (hI ht) _ hp _ hx
    have h₂ : |F.speed (j.val+t) a - Q t * F.regular j a| ≤ J*step n := hj n t ht a
    have hq := hQ t
    have hK₁ : J ≤ K := le_add_of_nonneg_right hH
    have hK₂ : H ≤ K := le_add_of_nonneg_left hJ
    calc
      |E t| = |(F.speed (j.val+t) a - Q t * F.regular j a) +
          Q t * (F.regular j a - (w.get j).vel z)| := by
            unfold E a z
            congr 1
            ring
      _ ≤ |F.speed (j.val+t) a - Q t * F.regular j a| +
          |Q t * (F.regular j a - (w.get j).vel z)| := abs_add_le _ _
      _ ≤ J*step n + Q t*(H*(step n+|D t|)) := by
            rw [abs_mul, abs_of_nonneg hq]
            exact add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hq)
      _ ≤ K*(step n+|D t|) + Q t*(K*(step n+|D t|)) := by
            gcongr
            exact le_add_of_nonneg_right (abs_nonneg _)
      _ = _ := by ring
  have dz : D 0 = f j.val-x := by simp [D, P, g0]
  have do' : D 1 = f (j.val+1)-y := by simp [D, P, clock_one he', g1]
  rw [← dz] at hs ⊢
  rw [← do']
  exact barrier he hK hD (fun t _ => hP t) clock_zero hI (fun t _ => hQ t) hb hs

theorem slot_limit (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Arc (schedule w hw n).speed (f n) w.length) (j : Fin w.length)
    {x y : ℝ} (hxy : (w.get j).Flight x y)
    (hx : Tendsto (fun n => f n j.val) atTop (𝓝 x)) :
    Tendsto (fun n => f n (j.val+1)) atTop (𝓝 y) := by
  obtain ⟨d,A,hd,h⟩ := slot_bound w hw j hxy
  have ht : Tendsto (fun n => (|f n j.val-x|+step n)*A) atTop (𝓝 0) := by
    simpa using (((hx.sub_const x).abs.add step_limit).mul_const A)
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [ht.eventually_lt_const hd, ht.eventually_lt_const hp] with n hn hm
  rw [Real.dist_eq]
  exact (h n _ (hf n) hn.le).trans_lt hm

theorem pass_limit (f : ℕ → ℝ → ℝ) (hf : ∀ n, Arc (schedule w hw n).speed (f n) w.length)
    {x y : ℝ} (hxy : Flights w x y) (hx : ∀ n, f n 0 = x) :
    Tendsto (fun n => f n w.length) atTop (𝓝 y) := by
  have hi (j : ℕ) (hj : j ≤ w.length) :
      ∃ z, Flights (w.drop j) z y ∧ Tendsto (fun n => f n j) atTop (𝓝 z) := by
    induction j with
    | zero =>
      refine ⟨x, by simpa using hxy, ?_⟩
      simp only [Nat.cast_zero, hx]
      exact tendsto_const_nhds
    | succ j ih =>
      obtain ⟨u,hu,ht⟩ := ih (by omega)
      have h' : j < w.length := by omega
      rw [List.drop_eq_getElem_cons h'] at hu
      obtain ⟨z,hz,hy⟩ := hu
      refine ⟨z,hy,?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using slot_limit w hw f hf ⟨j,h'⟩ hz ht
  obtain ⟨z,hz,ht⟩ := hi w.length le_rfl
  simp only [List.drop_length, Flights] at hz
  rw [hz] at ht
  exact ht

end Thirteen.Pulse
