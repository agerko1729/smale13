module

public import Thirteen.Robust.Sard
public import Thirteen.Robust.Comparison
public import Thirteen.Pulse.Speed
public import Thirteen.Pulse.Global

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology
open scoped NNReal

variable {L : ℕ} {F : Forcing L} {a b T : ℝ}

def drift (F : Forcing L) (p t x : ℝ) : ℝ := F.speed t x + p

structure Corridor (F : Forcing L) (a b T : ℝ) where
  u : ℝ → ℝ → ℝ → ℝ
  H : ℝ
  K : ℝ≥0
  time : 0 < T
  period : F.omega*T = 2*Real.pi
  pos : 0 < H
  start : ∀ p x, x ∈ Icc a b → u p x 0 = x
  arc : ∀ p x, x ∈ Icc a b → Pulse.Arc (drift F p) (u p x) T
  bound : ∀ p ∈ Icc 0 1, ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, |u p x t| < H
  lip : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F.speed t) (Metric.closedBall 0 H)

theorem corridor_exists {w : ℝ → ℝ → ℝ} (hT : 0 < T) (hper : F.omega*T = 2*Real.pi)
    (hw : ∀ x ∈ Icc a b, w x 0 = x ∧ Pulse.Arc F.speed (w x) T) :
    ∃ C : Corridor F a b T, C.u 0 = w := by
  obtain ⟨B,hB⟩ := Pulse.speed_bound F
  have hB' := (abs_nonneg _).trans (hB 0 0)
  have hbnd (p t x : ℝ) : |drift F p t x| ≤ B+|p| :=
    (abs_add_le _ _).trans (add_le_add_left (hB t x) _)
  have hs (p : ℝ) : ContDiff ℝ 1 (Function.uncurry (drift F p)) :=
    (Pulse.speed_smooth F).add contDiff_const
  choose v hv hd using fun p x => Pulse.exists_arc (hs p) (hbnd p) hT.le x
  let u := fun p => if p = 0 then w else v p
  have hu (p x : ℝ) (hx : x ∈ Icc a b) : u p x 0 = x ∧ Pulse.Arc (drift F p) (u p x) T := by
    by_cases h : p = 0
    · subst p
      have he : drift F 0 = F.speed := by funext t z; simp [drift]
      simpa [u,he] using hw x hx
    · simpa [u,h] using And.intro (hv p x) (hd p x)
  let H := |a|+|b|+(B+1)*T+1
  have hb (p : ℝ) (hp : p ∈ Icc 0 1) (x : ℝ) (hx : x ∈ Icc a b)
      (t : ℝ) (ht : t ∈ Icc 0 T) : |u p x t| < H := by
    have hf := (hu p x hx).2
    have he := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hf z hz).differentiableAt) (C := B+1)
      (fun z hz => by
        rw [(hf z hz).deriv, Real.norm_eq_abs]
        exact (hbnd _ _ _).trans (by rw [abs_of_nonneg hp.1]; linarith [hp.2]))
      (convex_Icc 0 T) ⟨le_rfl,hT.le⟩ ht
    rw [(hu p x hx).1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
    have hi : |x| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
    dsimp only [H]
    linarith [abs_sub_abs_le_abs_sub (u p x t) x, mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ B+1 by linarith)]
  obtain ⟨K,hK⟩ := Pulse.compact_lip (Pulse.speed_smooth F) 0 T 0 H
  exact ⟨⟨u,H,K,hT,hper,by dsimp [H]; positivity,fun p x hx => (hu p x hx).1,
    fun p x hx => (hu p x hx).2,hb,hK⟩,by simp [u]⟩

namespace Corridor
variable (C : Corridor F a b T)

theorem compare {p q x y : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hpq : p ≤ q) (hxy : x ≤ y)
    (hpos : p < q ∨ x < y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (y-x+(q-p)/2*t)*Real.exp (-((C.K : ℝ)+1)*t) ≤ C.u q y t - C.u p x t ∧
      C.u q y t - C.u p x t ≤ (y-x+2*(q-p)*t)*Real.exp (((C.K : ℝ)+1)*t) := by
  let D := fun t => C.u q y t - C.u p x t
  let E := fun t => drift F q t (C.u q y t) - drift F p t (C.u p x t)
  have h0 : D 0 = y-x := by simp only [D,C.start _ _ hx,C.start _ _ hy]
  have hh := sensitivity (D := D) (E := E) (T := T) (K := C.K) (p := q-p)
    C.K.coe_nonneg (sub_nonneg.mpr hpq) (by rw [h0]; exact sub_nonneg.mpr hxy)
    (by simpa only [h0,sub_pos] using hpos)
    (fun s hs => (C.arc _ _ hy s hs).fun_sub (C.arc _ _ hx s hs)) (by
      intro s hs
      have hu (p : ℝ) (hp : p ∈ Icc 0 1) (x : ℝ) (hx : x ∈ Icc a b) :
          C.u p x s ∈ Metric.closedBall 0 C.H := by
        simpa [Metric.mem_closedBall,Real.dist_eq] using (C.bound p hp x hx s hs).le
      have h := (C.lip s hs).dist_le_mul _ (hu _ hq _ hy) _ (hu _ hp _ hx)
      have he : E s - (q-p) = F.speed s (C.u q y s) - F.speed s (C.u p x s) := by
        dsimp [E,drift]; ring
      rw [he]
      simpa only [Real.dist_eq] using h) t ht
  rwa [h0] at hh

theorem ordered {p : ℝ} (hp : p ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    StrictMonoOn (fun x => C.u p x t) (Icc a b) := by
  intro x hx y hy hxy
  have h := (C.compare hp hp hx hy le_rfl hxy.le (Or.inr hxy) ht).1
  simp only [sub_self,zero_div,zero_mul,add_zero] at h
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hxy) (Real.exp_pos _)).trans_le h)

def endAt (p x : ℝ) : ℝ := C.u p x T

def displacement (p x : ℝ) : ℝ := C.endAt p x - x

def lo : ℝ := Real.exp (-((C.K : ℝ)+1)*T)

def hi : ℝ := Real.exp (((C.K : ℝ)+1)*T)

theorem parameter_dist {x p q : ℝ} (hx : x ∈ Icc a b)
    (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    (T/2*C.lo)*|p-q| ≤ |C.displacement p x-C.displacement q x| ∧
      |C.displacement p x-C.displacement q x| ≤ (2*T*C.hi)*|p-q| := by
  wlog h : q ≤ p generalizing p q
  · have hz := this hq hp (le_of_not_ge h)
    simpa only [abs_sub_comm q p,abs_sub_comm (C.displacement q x)] using hz
  rcases h.eq_or_lt with rfl|h
  · simp
  have ht : T ∈ Icc 0 T := ⟨C.time.le,le_rfl⟩
  have ha := C.compare hq hp hx hx h.le le_rfl (Or.inl h) ht
  simp only [sub_self,zero_add] at ha
  have he : C.displacement p x-C.displacement q x = C.u p x T-C.u q x T := by
    dsimp [displacement,endAt]; ring
  have hpos : 0 ≤ C.u p x T-C.u q x T := by
    have hpq := sub_pos.mpr h
    have ht' := C.time
    exact le_trans (by positivity) ha.1
  rw [abs_of_nonneg (sub_nonneg.mpr h.le), he, abs_of_nonneg hpos]
  unfold lo hi
  constructor
  · convert ha.1 using 1; ring
  · convert ha.2 using 1; ring

theorem good_parameter {R : ℕ} (X : Fin (R+1) → ℝ) (hx : ∀ i, X i ∈ Icc a b)
    (ha : Alternates (fun i => C.displacement 0 (X i))) :
    ∃ p ∈ Icc 0 1, Alternates (fun i => C.displacement p (X i)) ∧
      ∀ x ∈ Icc a b, C.displacement p x = 0 → ¬ HasDerivAt (C.displacement p) 0 x := by
  have hT := C.time
  let U : ℝ≥0 := ⟨2*T*C.hi, by unfold hi; positivity⟩
  have hl (i : Fin (R+1)) :
      LipschitzOnWith U (fun p => C.displacement p (X i)) (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    exact (C.parameter_dist (hx i) hp hq).2
  have hc (i : Fin (R+1)) := (hl i).continuousOn 0 ⟨le_rfl,zero_le_one⟩
  have he : ∀ᶠ p in 𝓝[Icc 0 1] (0 : ℝ), Alternates (fun i => C.displacement p (X i)) :=
    eventually_all.mpr fun i => ((hc i.castSucc).mul (hc i.succ)).eventually_lt
      tendsto_const_nhds (ha i)
  obtain ⟨e,he',he⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hm : Ioo 0 (min 1 e) ⊆ Icc (0 : ℝ) 1 :=
    fun _ h => ⟨h.1.le,h.2.le.trans (min_le_left _ _)⟩
  obtain ⟨p,hp,hgood⟩ := regular_parameter (I := Icc a b) (D := C.displacement)
    (K := T/2*C.lo) (lt_min zero_lt_one he') (by unfold lo; positivity)
    (fun _ h _ h' _ hx' => (C.parameter_dist hx' (hm h) (hm h')).1)
  have hball : p ∈ Metric.ball 0 e := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp.1]
    exact hp.2.trans_le (min_le_right _ _)
  exact ⟨p,hm hp,he ⟨hball,hm hp⟩,hgood⟩

theorem end_deriv_pos {x p d : ℝ} (hx : x ∈ Ioo a b) (hp : p ∈ Icc 0 1)
    (hd : HasDerivAt (C.endAt p) d x) : 0 < d := by
  let g := fun y => C.endAt p y - C.lo*y
  have hm : MonotoneOn g (Icc a b) := by
    intro v hv w hw hvw
    rcases hvw.eq_or_lt with rfl | hvw
    · rfl
    have ht : T ∈ Icc 0 T := ⟨C.time.le,le_rfl⟩
    have h := (C.compare hp hp hv hw le_rfl hvw.le (Or.inr hvw) ht).1
    simp only [sub_self,zero_div,zero_mul,add_zero] at h
    change (w-v)*C.lo ≤ C.endAt p w-C.endAt p v at h
    unfold g
    linarith only [h]
  have he : HasDerivAt g (d-C.lo) x := by
    simpa only [mul_one] using hd.fun_sub ((hasDerivAt_id' x).const_mul C.lo)
  have h := hm.derivWithin_nonneg (x := x)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),he.deriv] at h
  exact lt_of_lt_of_le (Real.exp_pos _) (sub_nonneg.mp h)

end Corridor

end Thirteen.Robust
