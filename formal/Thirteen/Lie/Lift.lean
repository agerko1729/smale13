module

public import Thirteen.Lie.Equation

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Word Filter Topology

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

/-- Finite sums with symbolic scalar coefficients. -/
inductive Lift : (ℝ → ℝ → E) → Prop
  | one {a : Family} (h : Sym a) (v : E) : Lift (fun t x => a t x • v)
  | add {a b : ℝ → ℝ → E} (h : Lift a) (k : Lift b) : Lift (fun t x => a t x + b t x)

namespace Lift
variable {a b : ℝ → ℝ → E}

theorem const (v : E) : Lift (fun _ _ => v) := by simpa using one (Sym.const 1) v

theorem smul {f : Family} (h : Lift a) (hf : Sym f) :
    Lift (fun t x => f t x • a t x) := by
  induction h with
  | one k v => simpa only [mul_smul] using one (hf.mul k) v
  | add h k ih jh => simpa only [smul_add] using ih.add jh

theorem sub (h : Lift a) (k : Lift b) : Lift (fun t x => a t x - b t x) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (k.smul (Sym.const (-1)))

theorem times (h : Lift a) (v : E) : Lift (fun t x => a t x * v) := by
  induction h with
  | one k w => simpa only [smul_mul_assoc] using one k (w*v)
  | add h k ih jh => simpa only [add_mul] using ih.add jh

theorem mul (h : Lift a) (k : Lift b) : Lift (fun t x => a t x * b t x) := by
  induction k with
  | one k v => simpa only [mul_smul_comm] using (h.times v).smul k
  | add k l ih jh => simpa only [mul_add] using ih.add jh

theorem map (h : Lift a) (D : E →L[ℝ] E) : Lift (fun t x => D (a t x)) := by
  induction h with
  | one k v => simpa only [map_smul] using one k (D v)
  | add h k ih jh => simpa only [map_add] using ih.add jh

theorem eval (h : Lift a) (U : E →L[ℝ] ℝ) : Sym (fun t x => U (a t x)) := by
  induction h with
  | one k v => simpa only [map_smul,smul_eq_mul] using k.mul (Sym.const (U v))
  | add h k ih jh => simpa only [map_add] using ih.add jh

end Lift

theorem mode_sym (p : ℝ) : Sym (fun _ x => Sums.mode p x) :=
  ((Sym.const p).mul Sym.label).exp

variable (D : E →L[ℝ] E) (p q : ℝ) (n : ℕ) (C : E)

def trial (t x : ℝ) := Equation.approx D t (Sums.mode p x • (1:E)) (Sums.mode q x • C) n

def increment (t x : ℝ) :=
  (Sums.mode p x • (1:E) * D (trial D p q n C t x) + Sums.mode q x • C) *
    trial D p q n C t x

theorem trial_zero (x : ℝ) : trial D p q n C 0 x = 1 := Equation.approx_zero _ _ _ _

theorem trial_succ (t x : ℝ) :
    trial D p q (n+1) C t x = 1 - t • increment D p q n C t x := rfl

theorem lift_inc (h : Lift (trial D p q n C)) : Lift (increment D p q n C) :=
  ((((Lift.one (mode_sym p) 1).mul (h.map D)).add (Lift.one (mode_sym q) C)).mul h)

theorem lift_trial : Lift (trial D p q n C) := by
  induction n with
  | zero => exact Lift.const 1
  | succ n ih => exact (Lift.const 1).sub ((lift_inc D p q n C ih).smul Sym.time)


variable (J : E →L[ℝ] ℝ)

def dr (t x : ℝ) := t * Sums.mode p x * J (trial D p q n C t x)

theorem dr_zero (x : ℝ) : dr D p q n C J 0 x = 0 := by simp [dr]
theorem dr_sym : Sym (dr D p q n C J) :=
  (Sym.time.mul (mode_sym p)).mul ((lift_trial D p q n C).eval J)

theorem logunit_analytic : AnalyticAt ℝ (fun x : ℝ => Real.log (1+x)) 0 := by
  fun_prop (disch := norm_num)

def model : Jet :=
  ⟨fun t x => x + Real.log (1 + dr D p q n C J t x),
    Sym.label.add ((dr_sym D p q n C J).center (dr_zero D p q n C J) logunit_analytic),
    by simp [dr_zero]⟩

theorem model_value : Near (fun t x => Real.exp ((model D p q n C J).go t x) =
    Real.exp x * (1 + dr D p q n C J t x)) := by
  intro x
  have h := ((dr_sym D p q n C J).cont x).tendsto
  simp only [dr_zero] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))] with z e
  simp only [model,Real.exp_add,Real.exp_log (by linarith : 0 < 1 + dr D p q n C J z.1 z.2)]


theorem to_log {P Y : Jet} {k : ℕ} {a : Family} (ha : Sym a)
    (e : Near (fun t x => Real.exp (P.go t x) - Real.exp (Y.go t x) =
      t^k * Real.exp x * a t x)) : P.Diff Y k (a 0) := by
  let φ := dslope Real.exp 0
  have hφ : AnalyticAt ℝ φ 0 := analytic_dslope analyticAt_rexp
  have eφ : φ 0 = 1 := by simp [φ,dslope_same]
  have h0 := (P.sym.sub Y.sym).center (fun x => by rw [P.zero,Y.zero,sub_self]) hφ
  have h1 := (P.sym.sub Y.sym).center (fun x => by rw [P.zero,Y.zero,sub_self])
    (hφ.inv (by simp [eφ]))
  refine ⟨_, ((Sym.label.sub Y.sym).exp.mul ha).mul h1, by simp [P.zero,Y.zero,eφ],
    fun x => ?_⟩
  filter_upwards [e x,(h0.cont x).eventually_ne (y := 0) (by simp [P.zero,Y.zero,eφ])]
    with z he hn
  rw [exp_diff] at he
  rw [Real.exp_sub,Pi.inv_apply]
  unfold φ at *
  field_simp
  linear_combination he

theorem model_diff :
    (model D p q (n+1) 0 J).Diff (model D p q (n+1) C J) 2
      (fun x => J C * Sums.mode (p+q) x) := by
  let u := fun t x => Sums.mode p x * J (increment D p q n C t x - increment D p q n 0 t x)
  have hi (w : E) := lift_inc D p q n w (lift_trial D p q n w)
  have hu : Sym u := (mode_sym p).mul (((hi C).sub (hi 0)).eval J)
  have eu : u 0 = (fun x => J C * Sums.mode (p+q) x) := by
    ext x
    simp [u,increment,trial_zero,Sums.mode,add_mul,Real.exp_add]
    ring
  rw [← eu]
  apply to_log hu
  intro x
  filter_upwards [model_value D p q (n+1) 0 J x,model_value D p q (n+1) C J x]
    with z e₁ e₂
  rw [e₁,e₂]
  simp only [dr,trial_succ,map_sub,map_smul,smul_eq_mul,u]
  ring

end
end Thirteen.Lie
