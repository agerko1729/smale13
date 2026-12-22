module

public import Thirteen.Robust.Statement
public import Thirteen.Robust.Corridor
public import Thirteen.Robust.Hit

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

namespace Corridor
open Forcing
variable {L : ℕ} {F : Forcing L} {a b T p x : ℝ} (C : Corridor F a b T)

def graph (p x : ℝ) : Set Plane := F.lifted C.H (C.u p x) '' Icc 0 T

def radius (p x θ : ℝ) : ℝ := Real.sqrt (C.H-C.u p x (θ/F.omega))

include C in
theorem time_of_angle {θ : ℝ} (h : θ ∈ Icc 0 (2*Real.pi)) : θ/F.omega ∈ Icc 0 T :=
  ⟨div_nonneg h.1 F.omega_pos.le, (div_le_iff₀ F.omega_pos).mpr (by rw [mul_comm,C.period]; exact h.2)⟩

theorem radius_properties (hp : p ∈ Icc 0 1) (hx : x ∈ Icc a b)
    (he : C.endAt p x = x) :
    ContinuousOn (C.radius p x) (Icc 0 (2*Real.pi)) ∧ C.radius p x 0 = C.radius p x (2*Real.pi) ∧
    (∀ θ ∈ Icc 0 (2*Real.pi), 0 < C.radius p x θ) ∧
    C.graph p x = (fun θ => polar (C.radius p x θ) θ) '' Icc 0 (2*Real.pi) := by
  have hu := C.arc p x hx
  have hd : ContinuousOn (fun θ => C.u p x (θ/F.omega)) (Icc 0 (2*Real.pi)) :=
    hu.cont.comp (continuous_id.div_const F.omega).continuousOn (fun _ h => C.time_of_angle h)
  refine ⟨(continuousOn_const.sub hd).sqrt,?_,?_,?_⟩
  · unfold radius
    rw [zero_div,← C.period,mul_div_cancel_left₀ _ F.omega_pos.ne',C.start p x hx]
    exact congrArg (fun s => Real.sqrt (C.H-s)) he.symm
  · intro θ hθ
    exact Real.sqrt_pos.mpr (sub_pos.mpr (abs_lt.mp
      (C.bound p hp x hx _ (C.time_of_angle hθ))).2)
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨F.omega*t,⟨mul_nonneg F.omega_pos.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 F.omega_pos.le).trans_eq C.period⟩,?_⟩
      simp only [radius,lifted,mul_div_cancel_left₀ _ F.omega_pos.ne']
    · rintro ⟨θ,hθ,rfl⟩
      refine ⟨θ/F.omega,C.time_of_angle hθ,?_⟩
      simp only [radius,lifted,mul_div_cancel₀ _ F.omega_pos.ne']

theorem nested {R : ℕ} (hp : p ∈ Icc 0 1) {x : Fin R → ℝ} (hm : StrictMono x)
    (hx : ∀ i, x i ∈ Icc a b) (he : ∀ i, C.endAt p (x i) = x i) :
    Nested (fun i => C.graph p (x i)) := by
  refine ⟨fun i => C.radius p (x i),fun i => C.radius_properties hp (hx i) (he i),?_⟩
  intro θ hθ i j hij
  have ht := C.time_of_angle hθ
  exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (abs_lt.mp (C.bound p hp _ (hx j) _ ht)).2.le)
    (sub_lt_sub_left (C.ordered hp ht (hx i) (hx j) (hm hij)) _)

end Corridor

end Thirteen.Robust
