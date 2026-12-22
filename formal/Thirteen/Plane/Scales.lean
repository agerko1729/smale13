module

public import Thirteen.Contraction.Main
public import Thirteen.Graph.Main

@[expose] public section

noncomputable section
namespace Thirteen

private def radix (h : ℕ) : ℕ := 2^(h+1)
private def bits (h : ℕ) : ℕ := 8*16^h

private theorem radix_large (h : ℕ) : h+1 < radix h := Nat.lt_two_pow_self

private theorem bits_eq (h : ℕ) :
    (radix h * radix h) * ((radix h * radix h)/2) = bits h := by
  unfold radix bits
  rw [pow_succ]
  have he : (2^h * 2) * (2^h * 2) = ((2^h)^2 * 2) * 2 := by ring
  rw [he, Nat.mul_div_cancel _ (by decide)]
  have hp : 16^h = (2^h)^4 := by
    change (2^4)^h = (2^h)^4
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hp]
  ring

private theorem bits_step (h : ℕ) : bits (h+1) = bits h * 16 := by
  simp only [bits,pow_succ,mul_assoc]

private theorem bits_ge (h : ℕ) : h ≤ bits h := by
  have he := radix_large h
  have hr : 2 ≤ radix h := by omega
  have hh := (Graph.budget_range hr).1
  rw [bits_eq] at hh
  omega

private theorem bits_mono : Monotone bits := fun _ _ h =>
  Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) h)

/-- A geometric scale of Boolean graph sizes allows all large degrees. -/
private theorem bracket_bits (K B : ℕ) (hB : 2^(bits K) ≤ B) :
    ∃ h, K < h ∧ B < 2^(bits h) ∧ 2^(bits h) ≤ B^16 := by
  have hex : ∃ h, B < 2^(bits h) := ⟨B, (bits_ge B).trans_lt Nat.lt_two_pow_self⟩
  let h := Nat.find hex
  have hh : B < 2^(bits h) := Nat.find_spec hex
  have hK : K < h := by
    by_contra! he
    exact (not_le_of_gt hh) ((Nat.pow_le_pow_right (by decide) (bits_mono he)).trans hB)
  have hp : 2^(bits (h-1)) ≤ B := le_of_not_gt (Nat.find_min hex (by change h-1 < h; omega))
  refine ⟨h,hK,hh,?_⟩
  rw [show h = (h-1)+1 by omega, bits_step, pow_mul]
  exact Nat.pow_le_pow_left hp _

private theorem graph_scale (J h : ℕ) (hJ : J ≤ h) :
    let r := radix h
    bits h ≤ Graph.budget r ∧ Graph.budget r ≤ 100 * bits h ∧
      SparseIncidence (Graph.budget r) 1 J (Graph.Wire r) (Fin r) Graph.scope Graph.table ∧
      Alternates (R := 2^(bits h)-1) (fun i =>
        weighted (Graph.Wire r) (Fin r) Graph.table Graph.coeff Graph.rate (i.val : ℝ)) := by
  let r := radix h
  have hh := radix_large h
  have hr : 2 ≤ r := by unfold r; omega
  have hm : r*r = 2^((2*h+1)+1) := by
    unfold r radix
    rw [← pow_add]
    congr 1
    omega
  rw [← bits_eq h]
  exact ⟨(Graph.budget_range hr).2.1, (Graph.budget_range hr).2.2,
    Graph.sparse (by omega),
    Graph.alternates_of_sign (Graph.gaussian_sign hm (Nat.mul_le_mul hr hr))⟩

private theorem pay_cost {D k m t p : ℕ} (hD : 441 ≤ D)
    (hc : (k*4^m*t)^(6400*(p+1)) ≤ D^((p+1)*1600)) : 21*(k*8^m*t) ≤ D := by
  let d := k * 4^m * t
  let B := k * 8^m * t
  have hBd : B ≤ d^2 := by
    have hk : k ≤ k^2 := by nlinarith
    have ht : t ≤ t^2 := by nlinarith
    have hx : 8^m ≤ (4^m)^2 := by
      calc
        _ ≤ (4^2)^m := Nat.pow_le_pow_left (by decide) m
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
    dsimp only [B,d]
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk hx) ht
  have heq : ((d^2)^2)^((p+1)*1600) = d^(6400*(p+1)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  have hs : (B^2)^((p+1)*1600) ≤ D^((p+1)*1600) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left hBd 2) _).trans (heq.le.trans hc)
  have hB : B^2 ≤ D := by
    by_contra! hl
    exact not_lt_of_ge hs (Nat.pow_lt_pow_left hl (by omega))
  change 21*B ≤ D
  rcases le_total B 21 with h|h
  · omega
  · exact (Nat.mul_le_mul_right B h).trans (by simpa only [pow_two] using hB)

/-- Arbitrarily high polynomial lower bounds at *every* sufficiently large cost. -/
theorem SPS_at_scale (C p : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ k m t R : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧ 21*(k*8^m*t) ≤ D ∧ C*D^p < R ∧
        ∃ c b : Fin k → Fin m → Fin t → ℝ,
          Alternates (R := R) (fun i => SPS k m t c b (i.val : ℝ)) := by
  obtain ⟨m,J,n₀,hm,hb⟩ := booleanProducts (6400*(p+1)) 1
  let K := J+n₀
  refine ⟨2^(bits K)+C+441, ?_⟩
  intro D hD
  have hkpow : 0 < 2^(bits K) := by positivity
  have hpos : 0 < D := by omega
  have hDp : 0 < D^p := pow_pos hpos p
  have hg : D ≤ D^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ hDp
  obtain ⟨h,hK,hlo,hhi⟩ := bracket_bits K (D^(p+1)) (by omega)
  obtain ⟨hnN,hN,hI,ha⟩ := graph_scale J h (by unfold K at hK; omega)
  have hn₀ : n₀ ≤ Graph.budget (radix h) := by
    have := bits_ge h
    unfold K at hK
    omega
  obtain ⟨k,t,hk,ht,hd,c,b,he⟩ := hb _ hn₀ _ _ _ _ hI Graph.coeff Graph.rate
  have hs : (k*4^m*t)^(6400*(p+1)) ≤ D^((p+1)*1600) := by
    calc
      _ ≤ 2^(Graph.budget (radix h)) := hd
      _ ≤ 2^(100 * bits h) := Nat.pow_le_pow_right (by decide) hN
      _ = (2^(bits h))^100 := by rw [mul_comm,pow_mul]
      _ ≤ ((D^(p+1))^16)^100 := Nat.pow_le_pow_left hhi 100
      _ = _ := by rw [← pow_mul, ← pow_mul]
  have hc := pay_cost (by omega : 441 ≤ D) hs
  have htgt : C*D^p < 2^(bits h)-1 := by
    have hh := Nat.mul_lt_mul_of_pos_right (by omega : C < D) hDp
    rw [← pow_succ'] at hh
    omega
  rw [he] at ha
  exact ⟨k,m,t,2^(bits h)-1,hk,hm,ht,hc,htgt,c,b,ha⟩

end Thirteen
