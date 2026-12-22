module

public import Thirteen.Classic.Half
public import Thirteen.Plane.Returns

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

/-- Paired half-excursions give strict first returns. Reversing the samples
accounts for the central inversion used in the monic normalization. -/
theorem paired_count {F : Polynomial ℝ} {μ w : ℝ} {R : ℕ}
    (hμ : 0 < μ) (hw : 0 < w) (hp : Paired F μ R) :
    (R : ℕ∞) ≤ (limitCycles (classicalField (normalized F μ w))).encard := by
  obtain ⟨a,b,U,W,X,hc,hu,hv,he,hx,hin,hsg⟩ := hp
  have hab : a ≤ b := (hin 0).1.trans (hin 0).2
  let V := classicalField (normalized F μ w)
  let P := returnMap V 0
  let u := fun s => axis F μ w (U s)
  let v := fun s => axis F μ w (W s)
  let J := Icc (u b) (u a)
  have huc : ContinuousOn u (Icc a b) := (axis_cont F μ w).comp_continuousOn hc
  have hua : StrictAntiOn u (Icc a b) := fun _ h _ h' hh => axis_anti F hμ hw (hu h h' hh)
  have hva : StrictAntiOn v (Icc a b) := fun _ h _ h' hh => axis_anti F hμ hw (hv h h' hh)
  have hcover : J ⊆ u '' Icc a b := intermediate_value_Icc' hab huc
  have hhit {s : ℝ} (hs : s ∈ Icc a b) : ∃ t z, StrictHit V 0 (u s) (v s) t z := by
    obtain ⟨l,h,h'⟩ := he s hs
    exact paired_hit hμ hw h h'
  have hP {s : ℝ} (hs : s ∈ Icc a b) : P (u s) = v s := by
    obtain ⟨_,_,h⟩ := hhit hs
    exact returnMap_eq h.toHit
  have hret : ∀ y ∈ J, ∃ s t z, StrictHit V 0 y s t z := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := hcover hy
    exact ⟨_,hhit hs⟩
  have hmono : MonotoneOn P J := by
    intro r hr s hs hrs
    obtain ⟨x,hx',rfl⟩ := hcover hr
    obtain ⟨y,hy',rfl⟩ := hcover hs
    rw [hP hx',hP hy']
    exact hva.antitoneOn hy' hx' (le_of_not_gt fun h => not_lt_of_ge hrs (hua hx' hy' h))
  let Y := fun i : Fin (R+1) => u (X i.rev)
  have hym : StrictMono Y := fun _ _ h => hua (hin _) (hin _) (hx (Fin.rev_lt_rev.mpr h))
  have hyj (i : Fin (R+1)) : Y i ∈ J :=
    ⟨hua.antitoneOn (hin _) ⟨hab,le_rfl⟩ (hin _).2,
      hua.antitoneOn ⟨le_rfl,hab⟩ (hin _) (hin _).1⟩
  have hd (i : Fin (R+1)) :
      P (Y i) - Y i = (U (X i.rev) - W (X i.rev)) / (w*Real.sqrt μ) := by
    unfold Y
    rw [hP (hin _)]
    dsimp only [u,v,axis]
    ring
  have ha : Alternates (fun i => P (Y i) - Y i) := by
    intro i
    dsimp only
    rw [hd,hd,Fin.rev_succ,Fin.rev_castSucc,div_mul_div_comm,mul_comm (_ - _) (_ - _)]
    exact div_neg_of_neg_of_pos (hsg i.rev) (by positivity)
  exact count_sign_returns hret hmono Y hym hyj ha

theorem paired_many {F : Polynomial ℝ} {μ : ℝ} {d R : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hp : Paired F μ R) : ManyCycles d R := by
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  have h := paired_count hμ hw hp
  obtain ⟨C,hC,hi⟩ := (le_encard_iff_exists_fin_injective _ _).mp h
  exact ⟨_,hm,he,normalized_zero F μ w,C,hi,fun i => (cycle_eval _ _).mp (hC i)⟩

end Thirteen.Classic
