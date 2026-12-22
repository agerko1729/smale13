module

public import Thirteen.Sums.Rates
public import Thirteen.Graph.Main

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

def radix (h : ℕ) : ℕ := 2^(h+1)
def bits (h : ℕ) : ℕ := 8*16^h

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
theorem bracket_bits (K B : ℕ) (hB : 2^(bits K) ≤ B) :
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

theorem graph_scale (J h : ℕ) (hJ : J ≤ h) :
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


theorem mesh_slope (r : ℕ) (hr : 0 < r) (x : Graph.Wire r → Bool) :
    ∃ a : ℕ, a < 2^(2*Graph.budget r) ∧
      Contraction.slope Graph.rate x = 2 * Graph.temperature r * a := by
  let N := Graph.budget r
  let m := r*r
  have hm : 0 < m := Nat.mul_pos hr hr
  have hi (v : Graph.Wire r) : Graph.place false v ≤ 2^N := by
    have hj : v.2.2.1.val ≤ m := Nat.le_of_lt v.2.2.1.isLt
    have hk : v.2.2.2.val ≤ 3*m := Nat.le_of_lt_succ v.2.2.2.isLt
    have he : m * v.2.2.1.val + v.2.2.2.val ≤ N := by
      apply (Nat.add_le_add (Nat.mul_le_mul_left m hj) hk).trans
      change m*m + 3*m ≤ 12*m*(3*m+1)
      nlinarith
    unfold Graph.place
    split_ifs
    · rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) he
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine ⟨Graph.total (Graph.place false) x, ?_, ?_⟩
  · change _ < 2^(2*N)
    calc
      _ ≤ ∑ _v : Graph.Wire r, 2^N := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs
        · exact hi v
        · exact Nat.zero_le _
      _ = Fintype.card (Graph.Wire r) * 2^N := by simp
      _ ≤ N * 2^N := Nat.mul_le_mul_right _ (Graph.sparse (J := r) le_rfl).size
      _ < 2^N * 2^N := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2^(2*N) := by rw [two_mul,pow_add]
  · simp only [Contraction.slope, Graph.total,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : x v <;> simp [h,Graph.rate]

/-- A qualitative compression with all exponents on an explicitly bounded
integer mesh. The number of factors stays fixed over the whole degree range. -/
theorem mesh_SPS (p : ℕ) :
    ∃ m b₀ : ℕ, 0 < m ∧ ∀ B ≥ b₀,
      ∃ k t R : ℕ, 0 < k ∧ 0 < t ∧ k*t ≤ B ∧ B^p ≤ R ∧
      ∃ z : ℝ, 0 < z ∧ ∃ c : Fin k → Fin m → Fin t → ℝ,
      ∃ a : Fin k → Fin m → Fin t → ℕ, (∀ i j l, a i j l < B^(3200*(p+1))) ∧
        Alternates (R := R) (fun i => SPS k m t c (fun u v w => z * a u v w) (i.val : ℝ)) := by
  obtain ⟨m,J,n₀,hm,hb⟩ := Contraction.booleanZ (1600*(p+1)) 1
  let K := J+n₀
  refine ⟨m,2^(bits K)+2,hm,?_⟩
  intro B hB
  have hkpow : 0 < 2^(bits K) := by positivity
  have hpos : 0 < B := by omega
  have hBp : 0 < B^p := pow_pos hpos p
  have hg : B ≤ B^(p+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ hBp
  obtain ⟨h,hK,hlo,hhi⟩ := bracket_bits K (B^(p+1)) (by omega)
  obtain ⟨hnN,hN,hI,ha⟩ := graph_scale J h (by unfold K at hK; omega)
  have hn₀ : n₀ ≤ Graph.budget (radix h) := by
    have := bits_ge h
    unfold K at hK
    omega
  let L := 2 * Graph.temperature (radix h)
  let N := Graph.budget (radix h)
  have hL : 0 < L := by
    have := Fintype.card_pos (α := Graph.Wire (radix h) → Bool)
    unfold L Graph.temperature
    positivity
  have hexp : 2^N ≤ B^(1600*(p+1)) := by
    calc
      _ ≤ 2^(100 * bits h) := Nat.pow_le_pow_right (by decide) hN
      _ = (2^(bits h))^100 := by rw [mul_comm,pow_mul]
      _ ≤ ((B^(p+1))^16)^100 := Nat.pow_le_pow_left hhi 100
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm (p+1)]
  have hexp' : 2^(2*N) ≤ B^(3200*(p+1)) := by
    rw [two_mul,pow_add,show 3200*(p+1) = 1600*(p+1)+1600*(p+1) by omega,pow_add]
    exact Nat.mul_le_mul hexp hexp
  let Z := fun s : ℝ => ∃ a : ℕ, a < 2^(2*N) ∧ s = L*a
  obtain ⟨k,t,hk,ht,hd,c,b,he,hEq⟩ := hb _ hn₀ _ _ _ _ hI Graph.coeff Graph.rate Z
    ⟨0,by positivity,by simp⟩ (mesh_slope _ (by unfold radix; positivity))
  have hsz : k*t ≤ B := by
    have hk' : k*t ≤ k*4^m*t := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact hk'.trans ((Nat.pow_le_pow_iff_left (by omega : 1600*(p+1) ≠ 0)).mp (hd.trans hexp))
  have hR : B^p ≤ 2^(bits h)-1 := by
    have ht' : B^p ≤ B^(p+1) := Nat.pow_le_pow_right hpos (by omega)
    omega
  choose a hmax hr using he
  rw [hEq, show b = (fun i j l => L * a i j l) from funext fun i => funext fun j =>
    funext fun l => hr i j l] at ha
  exact ⟨k,t,_,hk,ht,hsz,hR,L,hL,c,a,fun i j l => (hmax i j l).trans_le hexp',ha⟩

end Thirteen.Sums
