module

public import Thirteen.Basic
public import Thirteen.Plane.Exact
public import Sextic.DegreeTime

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

open MvPolynomial

private theorem period_congr {v w : Plane → Plane} {C : Set Plane}
    (h : EqOn v w C) : PeriodicImage v C → PeriodicImage w C := by
  rintro ⟨γ,hd,hn,hp,rfl⟩
  exact ⟨γ,fun t => h (mem_range_self t) ▸ hd t,hn,hp,rfl⟩

private theorem local_clock {V W : Hilbert16.Field} {C U : Set Plane}
    (hC : LimitCycle V C) (ho : IsOpen U) (hU : C ⊆ U)
    {c : Plane → ℝ} (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (he : ∀ z ∈ U, velocity W z = c z • velocity V z) : LimitCycle W C := by
  have hiff (A : Set Plane) (h : A ⊆ U) : PeriodicOrbit W A ↔ PeriodicOrbit V A := by
    change PeriodicImage (velocity W) A ↔ PeriodicImage (velocity V) A
    have h' : EqOn (velocity W) (fun z => c z • velocity V z) A := fun z hz => he z (h hz)
    rw [← periodicImage_rescale hc hp (v := velocity V)]
    exact ⟨period_congr h', period_congr h'.symm⟩
  obtain ⟨horb,G,hG,hCG,hiso⟩ := hC
  exact ⟨(hiff C hU).mpr horb, G ∩ U, hG.inter ho, subset_inter hCG hU,
    fun A hA hs => hiso A ((hiff A (hs.trans inter_subset_right)).mp hA)
      (hs.trans inter_subset_left)⟩

private theorem degree_pad (a : ℝ) (n : ℕ) :
    ((X 0 + C a : Forcing.PP)^n).totalDegree = n ∧ (X 0 + C a : Forcing.PP)^n ≠ 0 := by
  let q := (X 0 + C a : Forcing.PP)
  have hd : q.totalDegree = 1 := by
    rw [show q = X 0 + C a from rfl, totalDegree_add_eq_left_of_totalDegree_lt (by simp),
      totalDegree_X]
  have hn : q ≠ 0 := by intro h; simp [h] at hd
  change (q^n).totalDegree = n ∧ q^n ≠ 0
  refine ⟨?_,pow_ne_zero _ hn⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hn) hn, ih, hd]

/-- Raising both degrees by a factor strictly positive near the finite union
of the given cycles. An auxiliary clipped clock is positive on the whole plane. -/
theorem pad_degree {V : Hilbert16.Field} {l d R : ℕ} (hl : 0 < l) (hle : l ≤ d)
    (hV : ∀ i, (V i).totalDegree = l) (hR : (R : ℕ∞) ≤ (limitCycles V).encard) :
    ∃ W : Hilbert16.Field, (∀ i, (W i).totalDegree = d) ∧
      (R : ℕ∞) ≤ (limitCycles W).encard := by
  classical
  obtain ⟨G,hG,hinj⟩ := (le_encard_iff_exists_fin_injective _ _).mp hR
  have hk : IsCompact (⋃ i, G i) := isCompact_iUnion fun i => (hG i).1.isCompact
  have hk' : IsCompact ((fun z : Plane => z 0) '' (⋃ i, G i)) := hk.image (continuous_apply 0)
  obtain ⟨b,hb⟩ := hk'.bddBelow
  let a := 2 - b
  let q := (X 0 + C a : Forcing.PP)^(d-l)
  let W : Hilbert16.Field := fun j => q * V j
  have hW (i : Fin 2) : (W i).totalDegree = d := by
    have hn : V i ≠ 0 := by intro h; have := hV i; rw [h,totalDegree_zero] at this; omega
    obtain ⟨hd,hq⟩ := degree_pad a (d-l)
    change (q * V i).totalDegree = d
    rw [totalDegree_mul_of_isDomain (show q ≠ 0 from hq) hn, show q.totalDegree = d-l from hd,
      hV, Nat.sub_add_cancel hle]
  refine ⟨W,hW,(le_encard_iff_exists_fin_injective _ _).mpr ⟨G,?_,hinj⟩⟩
  let U := {z : Plane | 1 < z 0 + a}
  let c := fun z : Plane => (max 1 (z 0 + a))^(d-l)
  have ho : IsOpen U := isOpen_lt continuous_const ((continuous_apply 0).add continuous_const)
  have hc : Continuous c := (continuous_const.max ((continuous_apply 0).add continuous_const)).pow _
  have hp (z : Plane) : 0 < c z := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have he : ∀ z ∈ U, velocity W z = c z • velocity V z := by
    intro z hz
    have h : 1 < z 0 + a := hz
    funext j
    simp [velocity, W, q, c, max_eq_right h.le]
  intro i
  have hs : G i ⊆ U := by
    intro z hz
    have h : b ≤ z 0 := hb ⟨z,mem_iUnion_of_mem i hz,rfl⟩
    change 1 < z 0 + (2 - b)
    linarith
  exact local_clock (hG i) ho hs hc hp he

end Thirteen
