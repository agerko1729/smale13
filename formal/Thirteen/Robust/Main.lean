module

public import Thirteen.Robust.Cycles
public import Thirteen.Plane.Main

@[expose] public section

noncomputable section
namespace Thirteen.Robust
open Set Filter Topology
open scoped NNReal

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

theorem sps_many {d k m t R : ℕ} (hk : 0 < k) (hm : 0 < m) (ht : 0 < t)
    (hs : 21*(k*8^m*t) ≤ d) (hR : 0 < R) (c b : Fin k → Fin m → Fin t → ℝ)
    (ha : Alternates (R := R) (fun i => SPS k m t c b (i.val : ℝ))) : ManyCycles d R := by
  let X : Fin (R+1) → ℝ := fun i => i.val
  have hx : StrictMono X := by
    intro i j hij
    exact Nat.cast_lt.mpr hij
  obtain ⟨w,hw,Y,hY,hAl⟩ := realize_word hk hm ht c b X ha
  obtain ⟨F,hF⟩ := realize_pulses w (length_pos hR hY hAl) X Y hx hY hAl
  have hl : 6*w.length+3 ≤ d := by
    have hpos : 0 < k*8^m*t := by positivity
    have hw' : w.length ≤ 3*(k*8^m*t) := hw.trans_eq (by ac_rfl)
    omega
  exact traces_many F hx hF hl

/-- The bound is exceeded at every sufficiently large exact degree, with a
single nest in which all the counted cycles have hyperbolic first returns. -/
theorem superpolynomial (C p : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ R : ℕ, C*d^p < R ∧ ManyCycles d R := by
  obtain ⟨d₀,h₀⟩ := SPS_at_scale C p
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨k,m,t,R,hk,hm,ht,hs,hR,c,b,ha⟩ := h₀ d hd
  exact ⟨R,hR,sps_many hk hm ht hs (by omega) c b ha⟩

theorem negative_answer : NegativeAnswer := by
  intro C q
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨p,hp⟩ := exists_nat_gt q
  obtain ⟨d₀,hs⟩ := superpolynomial c p
  refine ⟨d₀+1,by omega,?_⟩
  intro d hd
  obtain ⟨N,hN,hV⟩ := hs d (by omega)
  refine ⟨N,?_,hV⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have he : (d : ℝ)^q ≤ (d : ℝ)^p := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hd' hp.le
  have hb := mul_le_mul hc.le he (by positivity) (by positivity)
  have hle : (c:ℝ)*(d:ℝ)^p < N := by exact_mod_cast hN
  exact hb.trans_lt hle


#print axioms negative_answer

end Thirteen.Robust
