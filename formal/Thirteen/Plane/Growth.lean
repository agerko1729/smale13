module

public import Thirteen.Graph.Main

@[expose] public section

noncomputable section
namespace Thirteen

/-- Transfer the sign changes to a sum of products of exponential sums.
The extra exponent pays for the exponential dependence on product depth. -/
theorem large_SPS_of (h : BooleanProducts) (C p : ℕ) :
    ∃ k m t R : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧ C*(k*8^m*t)^p < R ∧
      ∃ c b : Fin k → Fin m → Fin t → ℝ,
        Alternates (R := R) (fun i => SPS k m t c b (i.val : ℝ)) := by
  obtain ⟨m,J,n₀,hm,hb⟩ := h (400*p) 1
  obtain ⟨r,n,N,hn,hnN,hN,hI,ha⟩ := Graph.graph_bound J (n₀+(C+2)^2)
  obtain ⟨k,t,hk,ht,hd,c,b,he⟩ := hb N (by omega) _ _ _ _ hI Graph.coeff Graph.rate
  let d := k * 4^m * t
  let B := k * 8^m * t
  have hBd : B ≤ d^2 := by
    have hk' : k ≤ k^2 := by nlinarith
    have ht' : t ≤ t^2 := by nlinarith
    have hx : 8^m ≤ (4^m)^2 := by
      calc
        _ ≤ (4^2)^m := Nat.pow_le_pow_left (by decide) m
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
    dsimp only [B,d]
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk' hx) ht'
  have heq : ((d^2)^(2*p))^100 = d^(400*p) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  have hsz : (B^(2*p))^100 ≤ (2^n)^100 := by
    calc
      _ ≤ ((d^2)^(2*p))^100 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hBd _) _
      _ = _ := heq
      _ ≤ 2^N := hd
      _ ≤ 2^(100*n) := Nat.pow_le_pow_right (by decide) hN
      _ = _ := by rw [← pow_mul,mul_comm]
  have hBp : (B^p)^2 ≤ 2^n := by
    rw [← pow_mul,mul_comm p]
    by_contra! hl
    exact not_lt_of_ge hsz (Nat.pow_lt_pow_left hl (by decide))
  have hC : (C+2)^2 < 2^n := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hp : 0 < B^p := by dsimp [B]; positivity
  have hl : C*B^p < 2^n-1 := by
    have h' : (C+2)*B^p ≤ 2^n := by
      rcases le_total (B^p) (C+2) with hle|hle
      · exact (Nat.mul_le_mul_left _ hle).trans (by simpa only [pow_two] using hC.le)
      · exact (Nat.mul_le_mul_right _ hle).trans (by simpa only [pow_two] using hBp)
    rw [add_mul] at h'
    omega
  rw [he] at ha
  exact ⟨k,m,t,2^n-1,hk,hm,ht,hl,c,b,ha⟩

end Thirteen
