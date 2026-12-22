module

public import Thirteen.Robust.Polar
public import Thirteen.Plane.Count

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

namespace Corridor
open Forcing
variable {L : ℕ} {F : Forcing L} {a b T p x : ℝ} (C : Corridor F a b T)

def field (p : ℝ) (n : ℕ) : Hilbert16.Field := padded F C.H p n

def coord (s : ℝ) := label C.H s

def window := Icc (C.coord a) (C.coord b)

def ret (p : ℝ) (n : ℕ) := returnMap (C.field p n) 0

theorem init_below (hx : x ∈ Icc a b) : x < C.H :=
  C.start 0 x hx ▸ (abs_lt.mp (C.bound 0 ⟨le_rfl,zero_le_one⟩ x hx 0 ⟨le_rfl,C.time.le⟩)).2

theorem end_below (hp : p ∈ Icc 0 1) (hx : x ∈ Icc a b) : C.endAt p x < C.H :=
  (abs_lt.mp (C.bound p hp x hx T ⟨C.time.le,le_rfl⟩)).2

theorem coord_mono : StrictMonoOn C.coord (Icc a b) := fun _ hx _ hy h =>
  label_mono C.H (C.init_below hx) (C.init_below hy) h

theorem covered (hab : a ≤ b) : C.window ⊆ C.coord '' Icc a b :=
  intermediate_value_Icc hab (label_cont C.H).continuousOn

theorem hit (n : ℕ) (hp : p ∈ Icc 0 1) (hx : x ∈ Icc a b) :
    ∃ t f, StrictHit (C.field p n) 0 (C.coord x) (C.coord (C.endAt p x)) t f ∧
      f '' Icc 0 t = C.graph p x := by
  have h := padded_hit_image F n C.time C.period (C.bound p hp x hx) (C.arc p x hx)
  rwa [C.start p x hx] at h

theorem ret_eq (n : ℕ) (hp : p ∈ Icc 0 1) (hx : x ∈ Icc a b) :
    C.ret p n (C.coord x) = C.coord (C.endAt p x) := by
  obtain ⟨t,f,h,_⟩ := C.hit n hp hx
  exact returnMap_eq h.toHit

theorem window_hit (n : ℕ) (hp : p ∈ Icc 0 1) (hab : a ≤ b) (u : ℝ) (hu : u ∈ C.window) :
    ∃ t f, StrictHit (C.field p n) 0 u (C.ret p n u) t f := by
  obtain ⟨x,hx,rfl⟩ := C.covered hab hu
  obtain ⟨t,f,h,_⟩ := C.hit n hp hx
  rw [C.ret_eq n hp hx]
  exact ⟨t,f,h⟩

theorem ret_mono (n : ℕ) (hp : p ∈ Icc 0 1) (hab : a ≤ b) :
    MonotoneOn (C.ret p n) C.window := by
  intro u hu v hv huv
  obtain ⟨x,hx,rfl⟩ := C.covered hab hu
  obtain ⟨y,hy,rfl⟩ := C.covered hab hv
  have h : x ≤ y := le_of_not_gt fun h => not_lt_of_ge huv (C.coord_mono hy hx h)
  rw [C.ret_eq n hp hx,C.ret_eq n hp hy]
  exact (label_mono C.H).monotoneOn (C.end_below hp hx) (C.end_below hp hy)
    ((C.ordered hp ⟨C.time.le,le_rfl⟩).monotoneOn hx hy h)

theorem inverse_eq (n : ℕ) (hp : p ∈ Icc 0 1) (hx : x ∈ Icc a b) :
    C.endAt p x = C.H - (C.ret p n (C.coord x))^2 := by
  rw [C.ret_eq n hp hx,coord,label,neg_sq,Real.sq_sqrt (sub_nonneg.mpr (C.end_below hp hx).le)]
  ring

theorem end_cont (hp : p ∈ Icc 0 1) : ContinuousOn (C.endAt p) (Icc a b) := by
  intro x hx
  obtain ⟨t,f,h,_⟩ := C.hit 0 hp hx
  have hc : ContinuousAt (fun y => C.H - (C.ret p 0 (C.coord y))^2) x :=
    continuousAt_const.sub (((analyticReturn h).continuousAt.comp (label_cont C.H).continuousAt).pow 2)
  exact hc.continuousWithinAt.congr (fun _ hy => C.inverse_eq 0 hp hy) (C.inverse_eq 0 hp hx)

/-- A smooth change of coordinate preserves the return derivative at a fixed point. -/
theorem end_deriv (n : ℕ) (hp : p ∈ Icc 0 1) (hx : x ∈ Ioo a b) (he : C.endAt p x = x)
    {d : ℝ} (hd : HasDerivAt (C.ret p n) d (C.coord x)) :
    HasDerivAt (C.endAt p) d x := by
  have hx' := Ioo_subset_Icc_self hx
  have hh : 0 < C.H-x := sub_pos.mpr (C.init_below hx')
  have hne := (Real.sqrt_pos.mpr hh).ne'
  have hs : HasDerivAt C.coord (1/(2*Real.sqrt (C.H-x))) x := by
    refine (((hasDerivAt_const x C.H).fun_sub (hasDerivAt_id' x)).sqrt hh.ne').fun_neg.congr_deriv ?_
    ring
  have hfun : HasDerivAt (fun y => C.H - (C.ret p n (C.coord y))^2) d x := by
    refine ((hasDerivAt_const x C.H).fun_sub ((hd.comp x hs).pow 2)).congr_deriv ?_
    simp only [Function.comp_apply,C.ret_eq n hp hx',he]
    unfold coord label
    field_simp
    ring
  apply hfun.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
  exact C.inverse_eq n hp hu

end Corridor

end Thirteen.Robust
