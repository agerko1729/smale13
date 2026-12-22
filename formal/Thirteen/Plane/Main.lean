module

public import Thirteen.Basic
public import Thirteen.Plane.Count
public import Thirteen.Plane.Padding
public import Thirteen.Plane.Scales
public import Thirteen.Word.Main
public import Thirteen.Pulse.Main

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

private theorem length_pos {R : ℕ} (hR : 0 < R) {w : List Stage} {X Y : Fin (R+1) → ℝ}
    (hf : ∀ i, Flights w (X i) (Y i)) (ha : Alternates (fun i => Y i - X i)) :
    0 < w.length := by
  cases w with
  | cons _ _ => simp
  | nil =>
    let i : Fin R := ⟨0,hR⟩
    have he : X i.castSucc = Y i.castSucc := hf _
    have h : (Y i.castSucc-X i.castSucc)*(Y i.succ-X i.succ) < 0 := ha i
    rw [he,sub_self,zero_mul] at h
    exact (lt_irrefl _ h).elim

/-- At every sufficiently large degree both polynomial coordinates may have
that exact degree and the count exceeds any prescribed polynomial bound. -/
theorem superpolynomial (C p : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ V : Hilbert16.Field, (∀ i, (V i).totalDegree = d) ∧
      (↑(C*d^p+1) : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨d₀,h₀⟩ := SPS_at_scale C p
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨k,m,t,R,hk,hm,ht,hs,hR,c,b,ha⟩ := h₀ d hd
  let X : Fin (R+1) → ℝ := fun i => i.val
  have hx : StrictMono X := by
    intro i j hij
    exact Nat.cast_lt.mpr hij
  obtain ⟨w,hw,Y,hY,hAl⟩ := realize_word hk hm ht c b X ha
  obtain ⟨F,hF⟩ := realize_pulses w (length_pos (by omega) hY hAl) X Y hx hY hAl
  obtain ⟨a,hcount⟩ := F.traces_count hx hF
  have hl : 6*w.length+3 ≤ d := by
    have hpos : 0 < k*8^m*t := by positivity
    have hw' : w.length ≤ 3*(k*8^m*t) := hw.trans_eq (by ac_rfl)
    omega
  have hle : (↑(C*d^p+1) : ℕ∞) ≤ (R : ℕ∞) := by exact_mod_cast hR
  exact pad_degree (by omega) hl (F.exact_field a) (hle.trans hcount)

theorem hilbert_superpolynomial (C p : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (↑(C*d^p) : ℕ∞) < hilbertNumber d := by
  obtain ⟨d₀,h₀⟩ := superpolynomial C p
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨V,hV,hcount⟩ := h₀ d hd
  have hle : (limitCycles V).encard ≤ hilbertNumber d :=
    le_iSup₂_of_le V (show DegreeLE V d from fun i => (hV i).le) le_rfl
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (C*d^p)) (hcount.trans hle)

#print axioms superpolynomial
#print axioms hilbert_superpolynomial

end Thirteen
