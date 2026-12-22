module

public import Thirteen.OneEven.Cost
public import Thirteen.OneEven.Reflect

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning

def Acts (f : Family) (m : ℕ) (w : List Letter) : Prop :=
  ∀ (y : Knobs), y ∈ Knobs.square 1 → ∀ (q : ℕ → Param) (s : ℕ → ℝ) (x z : ℝ),
    Path atTop q y → Tendsto s atTop (𝓝 x) → 0 < x → Passes w x z →
    Tendsto (fun i => f.hi m 1 (q i) (s i) 0 / rho m (q i).1) atTop (𝓝 z)

/-- The two profiles share a unit slope at the peak. Bounds for the
lower endpoints and their chords cross on the four faces. -/
structure Board (D m : ℕ) (u v : List Letter) where
  plus : Family
  minus : Family
  shape₁ : ∀ y ∈ Knobs.square 1, Crest plus y 1
  shape₂ : ∀ y ∈ Knobs.square 1, Crest minus y 1
  depth₁ : ∀ r ∈ Icc (-1) 1, floor (plus.p (0,-1,r)) 0 1 < floor (minus.p (0,-1,r)) 0 1
  depth₂ : ∀ r ∈ Icc (-1) 1, floor (minus.p (0,1,r)) 0 1 < floor (plus.p (0,1,r)) 0 1
  tilt : ∀ h : ℝ, 0 < h → ∀ y z : ℝ, y < z → ∀ r : ℝ, ∀ t ∈ Icc 0 (1+1),
    plus.p (h,(y,r)) t ≤ plus.p (h,(z,r)) t ∧ minus.p (h,(z,r)) t ≤ minus.p (h,(y,r)) t
  tilt' : ∀ h : ℝ, 0 < h → ∀ y z : ℝ, y < z → ∀ r : ℝ, ∀ t ∈ Ioc 1 (1+1),
    plus.p (h,(y,r)) t < plus.p (h,(z,r)) t
  cross₁ : ∀ t ∈ Icc (-1) 1, ∀ a z : ℝ, a < z → ∀ᶠ q in incoming (t,-1),
    cost plus m 1 a z q < cost minus m 1 a z q
  cross₂ : ∀ t ∈ Icc (-1) 1, ∀ a z : ℝ, a < z → ∀ᶠ q in incoming (t,1),
    cost minus m 1 a z q < cost plus m 1 a z q
  polynomials : ∀ q : Param, 0 < q.1 → ∃ F : Polynomial ℝ,
    F.natDegree < D ∧ F.coeff 1 = 0 ∧ (∀ x, F.eval x + F.eval (-x) = 2*F.eval 0 + x^2) ∧
    ∀ t, 0 ≤ t → profile F 1 t = plus.p q t ∧ profile F (-1) t = minus.p q t
  realizes₁ : Acts plus m u
  realizes₂ : Acts minus m v

theorem top_edge {P : Param → Prop} {x : ℝ}
    (ht : ∀ y ∈ Icc (-1) 1, ∀ᶠ q in incoming (y,x), P q) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ Icc (-1) 1, P (h,(y,x)) := by
  have hc : Continuous (fun u : ℝ × ℝ => (u.1,(u.2,x))) := by fun_prop
  have H : ∀ᶠ h : ℝ in 𝓝 0, ∀ y ∈ Icc (-1) 1, 0 < h → P (h,(y,x)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hz : ∀ᶠ z : Param in 𝓝 (0,(y,x)), 0 < z.1 → P z := eventually_nhdsWithin_iff.mp (ht y hy)
    exact (hc.tendsto (0,y)).eventually hz
  filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with h hh hH y hy
  exact hH y hy hh

namespace Board
variable {D m R : ℕ} {u v : List Letter} (F : Board D m u v) {a z : ℝ}

def first (z : ℝ) (p : Param) :=
  F.plus.lo m 1 p z 0 - F.minus.lo m 1 p z 0
def second (a z : ℝ) (p : Param) :=
  mass m p.1 * Real.log (F.minus.separation m 1 a z p) -
    mass m p.1 * Real.log (F.plus.separation m 1 a z p)

theorem first_cont {h z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) :
    Continuous (fun y => F.first z (h,y)) :=
  (F.plus.low_cont_knobs hh zero_lt_one hz).sub (F.minus.low_cont_knobs hh zero_lt_one hz)

theorem second_cont {h a z : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hz : a < z) :
    Continuous (fun y => F.second a z (h,y)) := by
  have hf (f : Family) : Continuous (fun y => mass m h * Real.log (f.separation m 1 a z (h,y))) :=
    continuous_const.mul
      (((f.low_cont_knobs hh zero_lt_one ha).sub (f.low_cont_knobs hh zero_lt_one (ha.trans hz.le))).log
        (fun y => (f.sep_pos (p := (h,y)) hh zero_lt_one ha hz).ne'))
  exact (hf _).sub (hf _)

theorem first_mono {h z : ℝ} (hh : 0 < h) (hz : 0 < z) (hδ : rho m h*z ≤ 1) (r : ℝ) :
    StrictMono (fun x => F.first z (h,(x,r))) := by
  intro x y hxy
  let X := (h,(x,r))
  let Y := (h,(y,r))
  let T := 1+rho m h*z
  have ht : T ∈ Ioc 1 (1+1) :=
    ⟨lt_add_of_pos_right _ (mul_pos (rho_pos m hh) hz),add_le_add_right hδ _⟩
  have hT : 0 < T := zero_lt_one.trans ht.1
  have hx (f : Family) : Lower (mass m h) T (f.p X) (f.lo m 1 X z) := f.low (p := X) hh hT
  have hy (f : Family) : Lower (mass m h) T (f.p Y) (f.lo m 1 Y z) := f.low (p := Y) hh hT
  have hp := F.tilt h hh x y hxy r
  have h₁ := (hx F.plus).strictOrder (hy F.plus) (mass_pos m hh)
    (F.plus.pc _).continuous.continuousOn (F.plus.pc _).continuous.continuousOn
    le_rfl hT.le le_rfl le_rfl (fun t h' => (hp t ⟨h'.1.le,h'.2.le.trans ht.2⟩).1)
    (by rw [(hx F.plus).peak,(hy F.plus).peak]; exact F.tilt' h hh x y hxy r T ht)
  have h₂ := (hy F.minus).order (hx F.minus) (mass_pos m hh)
    le_rfl hT.le le_rfl le_rfl (fun t h' => (hp t ⟨h'.1.le,h'.2.le.trans ht.2⟩).2)
    (by rw [(hy F.minus).peak,(hx F.minus).peak]; exact (hp T ⟨hT.le,ht.2⟩).2)
  exact (sub_lt_sub_right h₁ _).trans_le (sub_le_sub_left h₂ _)

theorem second_eq (a z : ℝ) (p : Param) :
    F.second a z p = cost F.plus m 1 a z p - cost F.minus m 1 a z p := by
  unfold second cost
  ring

theorem first_lim (z : ℝ) (y : Knobs) :
    Tendsto (F.first z) (incoming y)
      (𝓝 (floor (F.plus.p (0,y)) 0 1 - floor (F.minus.p (0,y)) 0 1)) :=
  (track (incoming_path y) F.plus m z le_rfl zero_lt_one (by norm_num)).sub
    (track (incoming_path y) F.minus m z le_rfl zero_lt_one (by norm_num))

theorem align (ha : 0 < a) (hz : a < z) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ y ∈ Knobs.square 1, Matched F.plus F.minus m 1 a z (h,y) := by
  have hL := horizontal (P := fun q => F.first z q < 0) (b := 1)
    (fun t ht => (F.first_lim z (-1,t)).eventually_lt_const (sub_neg.mpr (F.depth₁ t ht)))
  have hR := horizontal (P := fun q => 0 < F.first z q) (b := 1)
    (fun t ht => (F.first_lim z (1,t)).eventually_const_lt (sub_pos.mpr (F.depth₂ t ht)))
  have hB := top_edge (P := fun q => F.second a z q < 0) (x := -1) (fun t ht =>
    (F.cross₁ t ht a z hz).mono (fun q h => (F.second_eq _ _ _).trans_lt (sub_neg.mpr h)))
  have hT := top_edge (P := fun q => 0 < F.second a z q) (x := 1) (fun t ht =>
    (F.cross₂ t ht a z hz).mono (fun q h => (sub_pos.mpr h).trans_eq (F.second_eq _ _ _).symm))
  have hheight : Tendsto (fun h => rho m h*z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (rho_lim m (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const z
  filter_upwards [self_mem_nhdsWithin,hheight.eventually_lt_const zero_lt_one,hL,hR,hB,hT]
    with h hh hhg hl hu h₁ h₂
  obtain ⟨y,hy,hy₁,hy₂⟩ := rectangle (F.first_cont hh (ha.trans hz).le)
    (F.second_cont hh ha.le hz) (F.first_mono hh (ha.trans hz) hhg.le)
    zero_lt_one zero_lt_one (fun t ht => ⟨hl t ht,hu t ht⟩)
    (fun t ht => ⟨h₁ t ht,h₂ t ht⟩)
  have he₁ : F.plus.lo m 1 (h,y) z 0 = F.minus.lo m 1 (h,y) z 0 := sub_eq_zero.mp hy₁
  have he₂ : Real.log (F.minus.separation m 1 a z (h,y)) =
      Real.log (F.plus.separation m 1 a z (h,y)) :=
    mul_left_cancel₀ (mass_pos m hh).ne' (sub_eq_zero.mp hy₂)
  have hsep := congrArg Real.exp he₂
  rw [Real.exp_log (F.minus.sep_pos (m := m) (p := (h,y)) hh zero_lt_one ha.le hz),
      Real.exp_log (F.plus.sep_pos (m := m) (p := (h,y)) hh zero_lt_one ha.le hz)] at hsep
  unfold Family.separation at hsep
  exact ⟨y,hy,hh,by linarith,he₁⟩

theorem calibration (ha : 0 < a) (hz : a < z) :
    ∃ y ∈ Knobs.square 1, ∃ q : ℕ → Param, Path atTop q y ∧
      ∀ i, Matched F.plus F.minus m 1 a z (q i) := by
  let S := {h : ℝ | ∃ y ∈ Knobs.square 1, Matched F.plus F.minus m 1 a z (h,y)}
  have H : 0 ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro e he
    obtain ⟨h,hh,hs⟩ := ((F.align ha hz).and
      ((eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨y,hy,hy'⟩ := hh
    have hp : 0 < h := hy'.pos
    exact ⟨h,⟨y,hy,hy'⟩,by simpa [Real.dist_eq,abs_of_pos hp] using hs⟩
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp H
  change ∀ i, ∃ y ∈ Knobs.square 1, Matched F.plus F.minus m 1 a z (g i,y) at hg
  choose r hr hh using hg
  have hc : IsCompact (Knobs.square 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨y,hy,e,he,he'⟩ := hc.tendsto_subseq hr
  exact ⟨y,hy,fun i => (g (e i),r (e i)),
    ⟨(hg'.comp he.tendsto_atTop).prodMk_nhds he',Eventually.of_forall (fun i => (hh (e i)).pos)⟩,
    fun i => hh (e i)⟩

variable {X A B : Fin (R+1) → ℝ}

def right (q : Param) (s : ℝ) := F.plus.hi m 1 q s 0
def left (a z : ℝ) (q : Param) (s : ℝ) :=
  F.minus.hi m 1 q (Mate F.plus F.minus m 1 a z q s) 0

theorem pair_at (hR : 0 < R) (ha : 0 < a) {q : Param} (h : Matched F.plus F.minus m 1 a z q)
    (hx : StrictMono X) (hin : ∀ i, X i ∈ Icc a z)
    (hs : Alternates (fun i => F.right q (X i)-F.left a z q (X i))) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree < D ∧ G.coeff 1 = 0 ∧
      (∀ x, G.eval x+G.eval (-x) = 2*G.eval 0+x^2) ∧ Paired (reflected G) μ R := by
  obtain ⟨G,hg,hg',hG,he⟩ := F.polynomials q h.pos
  let Y := fun i => Mate F.plus F.minus m 1 a z q (X i)
  have hY : StrictMono Y := fun i j hij => h.mono zero_lt_one ha.le (hin i) (hin j) (hx hij)
  have hsub : Icc a z ⊆ Ici 0 := fun _ ht => ha.le.trans ht.1
  have hp := h.pos
  refine ⟨G,mass m q.1,mass_pos m hp,hg,hg',hG,
    reflected_pair hR ((F.plus.high_cont_label (m := m) hp zero_lt_one).mono hsub)
      ((F.minus.high_cont_label (m := m) hp zero_lt_one).mono hsub)
      ((F.minus.low_cont_label (m := m) hp zero_lt_one).mono hsub)
      ((F.plus.high_mono (m := m) hp zero_lt_one).mono hsub)
      ((F.minus.high_mono (m := m) hp zero_lt_one).mono hsub)
      ((F.plus.low_anti (m := m) hp zero_lt_one).mono hsub)
      ((F.minus.low_anti (m := m) hp zero_lt_one).mono hsub) ?_ X Y hx hY ?_ hs⟩
  · intro t ht
    exact ⟨F.plus.excursion hp zero_lt_one (hsub ht) (fun s hs' => (he s hs').1),
      F.minus.excursion hp zero_lt_one (hsub ht) (fun s hs' => (he s hs').2)⟩
  · intro i
    obtain ⟨hu,hv⟩ := h.mate zero_lt_one ha.le (hin i)
    exact ⟨hin i,hu,hv.symm⟩

theorem pair (F : Board D m u v) (hR : 0 < R) (hx : StrictMono X) (hp : 0 < X 0)
    (hu : ∀ i, Passes u (X i) (A i)) (hv : ∀ i, Passes v (X i) (B i))
    (hs : Alternates (fun i => A i-B i)) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree < D ∧ G.coeff 1 = 0 ∧
      (∀ x, G.eval x+G.eval (-x) = 2*G.eval 0+x^2) ∧ Paired (reflected G) μ R := by
  let a := X 0/2
  let z := X (Fin.last R)+1
  have ha : 0 < a := half_pos hp
  have hin (i : Fin (R+1)) : X i ∈ Ioo a z :=
    ⟨(half_lt_self hp).trans_le (hx.monotone (Fin.zero_le i)),
      lt_of_le_of_lt (hx.monotone (Fin.le_last i)) (lt_add_one _)⟩
  obtain ⟨y,hy,q,hq,hm⟩ := F.calibration ha ((hin 0).1.trans (hin 0).2)
  let H := fun n i => F.right (q n) (X i)-F.left a z (q n) (X i)
  have hlim (i : Fin (R+1)) :
      Tendsto (fun n => H n i / rho m (q n).1) atTop (𝓝 (A i-B i)) := by
    have hip := ha.trans (hin i).1
    have h₁ := F.realizes₁ y hy q (fun _ => X i) _ _ hq tendsto_const_nhds hip (hu i)
    have hM := path_mate hq (F.shape₁ _ hy) (F.shape₂ _ hy) hm ha.le (hin i)
    have h₂ := F.realizes₂ y hy q _ _ _ hq hM hip (hv i)
    simpa only [H,right,left,sub_div] using h₁.sub h₂
  have h : ∀ᶠ n in atTop, Alternates (H n) := by
    apply eventually_all.mpr
    intro i
    have h' := ((hlim i.castSucc).mul (hlim i.succ)).eventually_lt_const (hs i)
    filter_upwards [h'] with n hn
    have hr := rho_pos m (hm n).pos
    rw [div_mul_div_comm,div_lt_iff₀ (mul_pos hr hr),zero_mul] at hn
    exact hn
  obtain ⟨n,hn⟩ := h.exists
  exact F.pair_at hR ha (hm n) hx (fun i => ⟨(hin i).1.le,(hin i).2.le⟩) hn

end Board
end Thirteen.Classic.OneEven
