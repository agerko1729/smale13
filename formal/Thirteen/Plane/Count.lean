module

public import Thirteen.Basic
public import Thirteen.Plane.Lift
public import Thirteen.Plane.Returns

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

namespace Forcing

theorem label_mono (b : ℝ) : StrictMonoOn (label b) (Iio b) := by
  intro x _ y hy hxy
  exact neg_lt_neg (Real.sqrt_lt_sqrt (sub_nonneg.mpr hy.le) (sub_lt_sub_left hxy b))

theorem label_cont (b : ℝ) : Continuous (label b) :=
  (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).neg

variable {L R : ℕ} (F : Forcing L) {X : Fin (R+1) → ℝ}

theorem traces_count (hx : StrictMono X) (hh : F.Traces X) :
    ∃ b : ℝ, (R : ℕ∞) ≤ (limitCycles (F.field b)).encard := by
  obtain ⟨T,b,u,hT,hper,hu,hm,ha⟩ := hh
  let I := Icc (X 0) (X (Fin.last R))
  let q := label b
  let J := Icc (q (X 0)) (q (X (Fin.last R)))
  have hi (i : Fin (R+1)) : X i ∈ I :=
    ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩
  have hib {s : ℝ} (hs : s ∈ I) : s ∈ Iio b :=
    (hu s hs).1 ▸ ((hu s hs).2 0 ⟨le_rfl,hT.le⟩).1
  have hob {s : ℝ} (hs : s ∈ I) : u s T ∈ Iio b :=
    ((hu s hs).2 T ⟨hT.le,le_rfl⟩).1
  have hq : StrictMonoOn q (Iio b) := label_mono b
  have hX : StrictMono (fun i => q (X i)) :=
    fun _ _ hij => hq (hib (hi _)) (hib (hi _)) (hx hij)
  have hj (i : Fin (R+1)) : q (X i) ∈ J :=
    ⟨hX.monotone (Fin.zero_le i), hX.monotone (Fin.le_last i)⟩
  have hsJ : J ⊆ q '' I := intermediate_value_Icc (hi 0).2 (label_cont b).continuousOn
  have hhit (s : ℝ) (hs : s ∈ I) :
      ∃ t z, StrictHit (F.field b) 0 (q s) (q (u s T)) t z := by
    have h := F.lifted_hit hT hper (hu s hs).2
    rwa [(hu s hs).1] at h
  let P := returnMap (F.field b) 0
  have hP (s : ℝ) (hs : s ∈ I) : P (q s) = q (u s T) := by
    obtain ⟨t,z,h⟩ := hhit s hs
    exact returnMap_eq h.toHit
  have hret : ∀ y ∈ J, ∃ s t z, StrictHit (F.field b) 0 y s t z := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := hsJ hy
    exact ⟨_, hhit s hs⟩
  have hmono : MonotoneOn P J := by
    intro x hx' y hy' hle
    obtain ⟨s,hs,rfl⟩ := hsJ hx'
    obtain ⟨t,ht,rfl⟩ := hsJ hy'
    have h : s ≤ t := le_of_not_gt fun h => not_lt_of_ge hle (hq (hib ht) (hib hs) h)
    rw [hP _ hs, hP _ ht]
    exact hq.monotoneOn (hob hs) (hob ht) (hm.monotoneOn hs ht h)
  have hals : Alternates (fun i => P (q (X i)) - q (X i)) := by
    have hpos (i : Fin (R+1)) (hp : 0 < u (X i) T - X i) :
        0 < P (q (X i)) - q (X i) := by
      rw [hP _ (hi i)]
      exact sub_pos.mpr (hq (hib (hi i)) (hob (hi i)) (sub_pos.mp hp))
    have hneg (i : Fin (R+1)) (hn : u (X i) T - X i < 0) :
        P (q (X i)) - q (X i) < 0 := by
      rw [hP _ (hi i)]
      exact sub_neg.mpr (hq (hob (hi i)) (hib (hi i)) (sub_neg.mp hn))
    intro i
    rcases mul_neg_iff.mp (ha i) with ⟨hp,hn⟩ | ⟨hn,hp⟩
    · exact mul_neg_of_pos_of_neg (hpos _ hp) (hneg _ hn)
    · exact mul_neg_of_neg_of_pos (hneg _ hn) (hpos _ hp)
  exact ⟨b, count_sign_returns hret hmono _ hX hj hals⟩

end Forcing
end Thirteen
