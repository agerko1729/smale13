module

public import Thirteen.Factory.Shrink

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (localTime local_cont)
open scoped BigOperators

/-- A profile negligible at a shrinking contact. -/
def Small (m : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, Continuous (fun u : Param × ℝ => f (localTime a c u) / rho m u.1.1)

namespace Small
variable {m : ℕ} {a : ℝ} {f g : ℝ → ℝ}

theorem zero : Small m a (fun _ => 0) := by
  intro c
  simpa using (continuous_const : Continuous (fun _ : Param × ℝ => (0:ℝ)))

theorem smooth_pow (hf : ContDiff ℝ 2 f) (ha : f a = 0) :
    Small m a (fun t => f t^(2*m+6)) := by
  intro c
  simpa only [Wells.power,mul_add,Nat.reduceMul] using Wells.shrink m a c hf ha

theorem add (hf : Small m a f) (hg : Small m a g) : Small m a (fun t => f t+g t) := by
  intro c
  simp only [add_div]
  exact (hf c).add (hg c)

theorem sub (hf : Small m a f) (hg : Small m a g) : Small m a (fun t => f t-g t) := by
  intro c
  simp only [sub_div]
  exact (hf c).sub (hg c)

theorem mul (hf : Small m a f) (hg : Continuous g) : Small m a (fun t => f t*g t) := by
  intro c
  simp only [mul_div_right_comm]
  exact (hf c).mul (hg.comp (local_cont _ _))

theorem mul' (hg : Small m a g) (hf : Continuous f) : Small m a (fun t => f t*g t) := by
  simpa only [mul_comm] using hg.mul hf

theorem divc (hf : Small m a f) (k : ℝ) : Small m a (fun t => f t/k) := by
  simpa only [div_eq_mul_inv] using hf.mul (continuous_const (y := k⁻¹))

theorem loss_mul (hf : Small m a (fun t => 1-f t)) (hg : Small m a (fun t => 1-g t))
    (hc : Continuous f) : Small m a (fun t => 1-f t*g t) := by
  have h := hf.add (hg.mul' hc)
  convert h using 1
  ext t
  ring

theorem loss_pow (hf : Small m a (fun t => 1-f t)) (hc : Continuous f) (n : ℕ) :
    Small m a (fun t => 1-f t^n) := by
  induction n with
  | zero => simpa using zero (m := m) (a := a)
  | succ n ih => simpa only [pow_succ'] using hf.loss_mul ih hc

theorem loss_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i, Small m a (fun t => 1-f i t)) (hc : ∀ i, Continuous (f i)) :
    Small m a (fun t => 1-∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero (m := m) (a := a)
  | @insert i s he ih => simpa only [Finset.prod_insert he] using (h i).loss_mul ih (hc i)

theorem in_prod {ι : Type*} (s : Finset ι) {i : ι} (hi : i ∈ s) {f : ι → ℝ → ℝ}
    (hc : ∀ j, Continuous (f j)) (hf : Small m a (f i)) :
    Small m a (fun t => ∏ j ∈ s, f j t) := by
  classical
  have h := hf.mul' (continuous_finsetProd (s.erase i) (fun j _ => hc j))
  simpa only [Finset.prod_erase_mul _ _ hi] using h

end Small
end Thirteen.Classic.OneEven
