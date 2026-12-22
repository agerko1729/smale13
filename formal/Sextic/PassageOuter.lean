module

public import Sextic.DegreeClearing
public import Sextic.PassageMaps
public import Sextic.PassageStrip
public import Sextic.PassageRegular

@[expose] public section

/-!
# The outer strip in the rational vector field

The auxiliary amplitude r is the eighth root of the width d.
The increasing time v is given by z = -2R + s d v, where s = ±1.
The coefficient extensions outside the strip are only used to define
bounded functions on the entire time line.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Sextic.Passage

open Family Strip

def atWidth (A : Degree.Data) (r : ℝ) : Degree.Data := { A with d := r ^ 8 }

def perturbed (A : Degree.Data) (r ε : ℝ) : Degree.Data := { atWidth A r with ε := ε }

/-- Horizontal velocity per unit vertical displacement. -/
def slope (A : Degree.Data) (t z : ℝ) : ℝ :=
  (1 + z / (2 * A.R) + Degree.Z A t z * Degree.L A t z +
    A.ε * Degree.J A t z - A.ε * Degree.B A t z) / Degree.Z A t z

theorem slope_eq (A : Degree.Data) (t z : ℝ) :
    slope A t z = Degree.rational A ![t,z] 0 / Degree.rational A ![t,z] 1 := rfl

theorem direction_abs (w : ℝ) : |direction w| = 1 := by
  unfold direction
  split <;> norm_num

theorem direction_mul_pos {w : ℝ} (hw : w ≠ 0) : 0 < direction w * w := by
  unfold direction
  split
  · simpa
  · rename_i h
    simpa using (lt_of_le_of_ne (not_lt.mp h) hw)

namespace Outer

variable (A : Degree.Data) (s : ℝ)

def Z (p : ℝ × ℝ) (x : ℝ) := Degree.Z (atWidth A p.1) x p.2
def L (p : ℝ × ℝ) (x : ℝ) := Degree.L (atWidth A p.1) x p.2
def J (p : ℝ × ℝ) (x : ℝ) := Degree.J (atWidth A p.1) x p.2

def F (p : ℝ × ℝ) (x : ℝ) := -s / (2 * A.K) * A.S.eval x / Z A p x
def G (p : ℝ × ℝ) (x : ℝ) := s * p.1 * J A p x / Z A p x
def H (p : ℝ × ℝ) (x : ℝ) := s * ((1 + p.2 / (2 * A.R)) / Z A p x + L A p x)

def box (δ : ℝ) := Icc (0 : ℝ) δ ×ˢ Icc (-2 * A.R - δ) (-2 * A.R + δ)

def atTime {δ : ℝ} (p : Width δ × ℝ) : ℝ × ℝ :=
  (p.1, -2 * A.R + offset 6 s p.1 p.2)

def coeffs {δ : ℝ} (hδ : δ ≤ 1) : Coeffs (Width δ × ℝ) (ℝ × ℝ) where
  domain := box A δ
  compact := isCompact_Icc.prod isCompact_Icc
  atTime := atTime A s
  cont := (continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.add
    (continuous_offset (continuous_subtype_val.comp continuous_fst) continuous_snd _ _))
  mem p := by
    change (p.1 : ℝ) ∈ Icc 0 δ ∧ _ ∈ Icc _ _
    refine ⟨p.1.2, ?_⟩
    have h := abs_le.mp (offset_bound 6 s (p.1 : ℝ) p.2)
    have hr := p.1.2
    have h' : (p.1 : ℝ) ^ 2 ≤ δ := by nlinarith [hr.1, hr.2]
    dsimp only [atTime]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem Z_zero {z : ℝ} (hz : z ≠ 0) (x : ℝ) : Z A (0,z) x = -Degree.gPrime A x := by
  simp only [Z, Degree.Z, atWidth, zero_pow (by norm_num : 8 ≠ 0),
    zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
  change -z ^ 2 * Degree.gPrime A x / z ^ 2 = _
  field_simp

theorem exists_box {a : ℝ} (hR : 0 < A.R) (hs : 0 < s * -Degree.gPrime A a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ box A δ, p.2 ≠ 0 ∧ 0 < s * Z A p a := by
  have hz : -2 * A.R ≠ 0 := by linarith
  have hc : ContinuousAt (fun p : ℝ × ℝ => s * Z A p a) (0,-2 * A.R) := by
    unfold Z Degree.Z Degree.gPrime atWidth
    dsimp
    fun_prop (disch := positivity)
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,-2 * A.R), p.2 ≠ 0 ∧ 0 < s * Z A p a :=
    (continuousAt_snd.eventually_ne hz).and
      (hc.eventually (eventually_gt_nhds (by dsimp only; rwa [Z_zero A hz])))
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr), min_le_left _ _, ?_⟩
  intro p hp
  apply hu
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  have hu' := min_le_right (1 : ℝ) (r / 2)
  change p.1 ∈ Icc _ _ ∧ p.2 ∈ Icc _ _ at hp
  dsimp only
  constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem regular {δ a : ℝ} (hδ : δ ≤ 1) (hK : 1 < A.K) (he : A.E.eval a ≠ 0)
    (hbox : ∀ p ∈ box A δ, p.2 ≠ 0 ∧ 0 < s * Z A p a) :
    Regular (coeffs A s hδ) (Z A) a ∧ Regular (coeffs A s hδ) (F A s) a ∧
    Regular (coeffs A s hδ) (G A s) a ∧ Regular (coeffs A s hδ) (H A s) a := by
  let C := coeffs A s hδ
  have x : Regular C (fun _ x => x) a := Regular.state
  have r : Regular C (fun p _ => p.1) a := Regular.time continuous_fst.continuousOn
  have z : Regular C (fun p _ => p.2) a := Regular.time continuous_snd.continuousOn
  have q : Regular C (fun _ x => Degree.gPrime A x) a :=
    (x.poly A.U).div ((x.poly A.E).pow 2) (fun _ _ => pow_ne_zero 2 he)
  have w := x.poly A.W
  have d := r.pow 8
  have ρ := d.pow 2
  have μ := d.pow 4
  have c : 2 < A.c := by
    unfold Degree.Data.c
    rw [lt_div_iff₀ (sub_pos.mpr hK)]
    linarith
  have hZ : Regular C (Z A) a := by
    refine (((z.pow 2).neg.mul q).add (ρ.mul w)).div ((z.pow 2).add ρ) ?_
    intro p hp
    have h := (hbox p hp).1
    positivity
  have hL : Regular C (L A) a := by
    refine (((((Regular.scalar 2).mul z).mul (ρ.pow 2)).mul x).mul
      ((Regular.scalar 1).sub (x.pow 2))).div
      (((z.pow 2).add (ρ.pow 2)).mul ((((Regular.scalar A.c).mul (z.pow 2)).add
      (((Regular.scalar (A.c - 2)).mul (ρ.pow 2)).mul (x.pow 2))).add (ρ.pow 3))) ?_
    intro p hp
    have h := (hbox p hp).1
    have hc : 0 < A.c := by linarith
    have hc' := sub_pos.mpr c
    have hp' : 0 ≤ p.1 := hp.1.1
    have hpz := sq_pos_of_ne_zero h
    let m := (p.1 ^ 8) ^ 2
    have hm : 0 ≤ m := sq_nonneg _
    change (p.2 ^ 2 + m ^ 2) * (A.c * p.2 ^ 2 + (A.c - 2) * m ^ 2 * a ^ 2 + m ^ 3) ≠ 0
    positivity
  have hJ : Regular C (J A) a := by
    refine ((μ.mul (w.pow 2)).mul (x.pow 2)).div
      (((z.pow 2).add ((μ.pow 2).mul (w.pow 2))).add (μ.pow 4)) ?_
    intro p hp
    have h := (hbox p hp).1
    positivity
  have hne : ∀ p ∈ C.domain, Z A p a ≠ 0 :=
    fun p hp => right_ne_zero_of_mul ((hbox p hp).2.ne')
  have hD : Regular C (fun p _ => 1 + p.2 / (2 * A.R)) a :=
    Regular.time (continuous_const.add (continuous_snd.div_const _)).continuousOn
  exact ⟨hZ, ((Regular.scalar _).mul (x.poly A.S)).div hZ hne,
    (((Regular.scalar s).mul r).mul hJ).div hZ hne,
    (Regular.scalar s).mul ((hD.div hZ hne).add hL)⟩

end Outer

namespace Outer

variable (A : Degree.Data) (s : ℝ)

def height (r v : ℝ) := -2 * A.R + s * r ^ 8 * v

theorem atTime_inside {δ : ℝ} (r : Width δ) (hs : |s| = 1) {v : ℝ}
    (hv : v ∈ region ((r : ℝ) ^ 6)) : atTime A s (r,v) = ((r : ℝ),height A s r v) := by
  unfold atTime height
  rw [offset_inside hs r.2.1 hv]

theorem B_inside {r : ℝ} (hr : r ≠ 0) (hs : s ^ 2 = 1) (v x : ℝ) :
    r ^ 8 * Degree.B (atWidth A r) x (height A s r v) = A.S.eval x / (2 * A.K) * weight v := by
  have he : (height A s r v + 2 * A.R) ^ 2 + (r ^ 8) ^ 2 = (r ^ 8) ^ 2 * (1 + v ^ 2) := by
    rw [show height A s r v + 2 * A.R = s * r ^ 8 * v by unfold height; ring,
      mul_pow, mul_pow, hs]
    ring
  change r ^ 8 * (r ^ 8 * A.S.eval x / (2 * A.K *
    ((height A s r v + 2 * A.R) ^ 2 + (r ^ 8) ^ 2))) = _
  rw [he]
  by_cases hk : A.K = 0
  · simp [hk]
  unfold weight
  field_simp

theorem finite_eq (hs : s ^ 2 = 1) {r : ℝ} (hr : r ≠ 0) (ε v x : ℝ)
    (hz : Z A (r,height A s r v) x ≠ 0) :
    ε * (F A s (r,height A s r v) x * weight v +
      G A s (r,height A s r v) x * (r * r ^ 6)) +
      r * (H A s (r,height A s r v) x * (r * r ^ 6)) =
      s * r ^ 8 * slope (perturbed A r ε) x (height A s r v) := by
  let z := height A s r v
  let p := (r,z)
  have hb := B_inside A s hr hs v x
  change ε * (-s / (2 * A.K) * A.S.eval x / Z A p x * weight v +
    s * r * J A p x / Z A p x * (r * r ^ 6)) +
    r * (s * ((1 + z / (2 * A.R)) / Z A p x + L A p x) * (r * r ^ 6)) =
      s * r ^ 8 * ((1 + z / (2 * A.R) + Z A p x * L A p x +
        ε * J A p x - ε * Degree.B (atWidth A r) x z) / Z A p x)
  change Z A p x ≠ 0 at hz
  change r ^ 8 * Degree.B (atWidth A r) x z = _ at hb
  rw [show -s / (2 * A.K) * A.S.eval x / Z A p x * weight v =
    -s * (A.S.eval x / (2 * A.K) * weight v) / Z A p x by ring, ← hb]
  generalize 1 + z / (2 * A.R) = u
  field_simp
  ring

def orient (a : ℝ) := -direction (Degree.gPrime A a)

abbrev Crossing {δ : ℝ} (hδ : δ ≤ 1) (a : ℝ) :=
  Patch (powerScale hδ 6).main (powerScale hδ 6).error
    (fun q => F A (orient A a) (atTime A (orient A a) q))
    (fun q => G A (orient A a) (atTime A (orient A a) q))
    (fun q => H A (orient A a) (atTime A (orient A a) q)) a

theorem exists_crossing {a : ℝ} (hR : 0 < A.R) (hK : 1 < A.K)
    (hE : A.E.eval a ≠ 0) (hq : Degree.gPrime A a ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (hd : δ ≤ 1) (P : Crossing A hd a),
      ∀ᶠ p in 𝓝 (a,0,0), ∀ t, 0 < orient A a * Z A (atTime A (orient A a) t) (P.state p t) := by
  have hs : 0 < orient A a * -Degree.gPrime A a := by
    simpa [orient] using direction_mul_pos hq
  obtain ⟨δ,hpos,hd,hbox⟩ := exists_box A (orient A a) hR hs
  obtain ⟨hZ,hF,hG,hH⟩ := regular A (orient A a) hd hK hE hbox
  have he : Nonempty (Crossing A hd a) := exists_patch hF.acts hG.acts hH.acts
  obtain ⟨P⟩ := he
  refine ⟨δ,hpos,hd,P,?_⟩
  have h := ((Regular.scalar (orient A a)).mul hZ).positive (fun t ht => (hbox t ht).2)
  exact (P.state_zero ▸ P.state_smooth.continuousAt.tendsto).eventually h

end Outer

namespace Outer

variable {A : Degree.Data} {δ a : ℝ} {hd : δ ≤ 1} (P : Crossing A hd a)

theorem finite
    (h : ∀ᶠ p in 𝓝 (a,0,0), ∀ t, 0 < orient A a * Z A (atTime A (orient A a) t) (P.state p t)) :
    ∀ᶠ p in 𝓝 (a,0,0), ∀ r : Width δ, 0 < (r : ℝ) → (r : ℝ) = p.2.2 →
      let s := orient A a
      let f := fun v => P.state p (r,v)
      let V := perturbed A r p.2.1
      f (-((r : ℝ) ^ 6)⁻¹) = p.1 ∧ f ((r : ℝ) ^ 6)⁻¹ = P.exitPoint p r ∧
      (∀ v ∈ region ((r : ℝ) ^ 6), 0 < s * Degree.Z V (f v) (height A s r v)) ∧
      ∀ v, (r : ℝ) ^ 6 * |v| < 1 →
        HasDerivAt f (s * (r : ℝ) ^ 8 * slope V (f v) (height A s r v)) v := by
  let s := orient A a
  have hs : |s| = 1 := by simp [s, orient, direction_abs]
  have hsq : s ^ 2 = 1 := by simp [s, orient]
  filter_upwards [finite_ode P, h] with p hp hz r hr heq
  obtain ⟨h₁,h₂,h₃⟩ := hp r (pow_pos hr 6)
  have hz' (v : ℝ) (hv : v ∈ region ((r : ℝ) ^ 6)) :
      0 < s * Z A (r, height A s r v) (P.state p (r,v)) := by
    have ht := hz (r,v)
    rwa [atTime_inside A s r hs hv] at ht
  refine ⟨h₁,h₂,hz',?_⟩
  intro v hv
  have hy := h₃ v hv
  change HasDerivAt _ (p.2.1 * (F A s (atTime A s (r,v)) _ * weight v +
    G A s (atTime A s (r,v)) _ * ((r : ℝ) * (r : ℝ) ^ 6)) +
    p.2.2 * (H A s (atTime A s (r,v)) _ * ((r : ℝ) * (r : ℝ) ^ 6))) v at hy
  rw [atTime_inside A s r hs hv.le, ← heq,
    finite_eq A s hsq hr.ne' _ _ _ (right_ne_zero_of_mul (hz' v hv.le).ne')] at hy
  exact hy

theorem limiting {K : ℕ} (hK : (K : ℝ) = A.K) (hR : 0 < A.R)
    (Q : FlowPatch (outerField K A.S (Degree.gPrime A) a) a) (d : Width δ) (hd₀ : (d : ℝ) = 0) :
    ∀ᶠ p in 𝓝 (a,0,0), P.exitPoint p d = Q.exitPoint (p.1,p.2.1) := by
  refine limit_exit P (by simp [powerScale, hd₀]) Q (Eventually.of_forall fun f v => ?_)
  have hz : -2 * A.R ≠ 0 := by linarith
  change F A (orient A a) (atTime A (orient A a) (d,v)) (f (d,v)) * weight v = _
  rw [show atTime A (orient A a) (d,v) = (0,-2*A.R) by simp [atTime, hd₀, offset],
    F, Z_zero A hz, outerField, orient, hK, div_neg]
  ring

end Outer

end Sextic.Passage
