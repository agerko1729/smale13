module

public import Thirteen.Tree.Gamma

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

/-- A polynomial degree loss can be paid while retaining the rate. -/
theorem scale {a d p : ℕ} (hp : 0 < p) (ha : 2 ≤ a) (hd : a^p ≤ d) :
    ∃ B : ℕ, a ≤ B ∧ B^p ≤ d ∧ d ≤ B^(2*p) := by
  have h : ∃ n : ℕ, d < (n+1)^p := by
    refine ⟨d, (Nat.lt_succ_self d).trans_le ?_⟩
    exact Nat.le_self_pow (by omega) _
  let B := Nat.find h
  have hB : d < (B+1)^p := Nat.find_spec h
  have hle : a ≤ B := by
    by_contra! hn
    have := Nat.pow_le_pow_left (by omega : B+1 ≤ a) p
    omega
  have hl : (B-1+1)^p ≤ d :=
    le_of_not_gt (Nat.find_min h (by change B-1 < B; omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ B)] at hl
  refine ⟨B,hle,hl,hB.le.trans ?_⟩
  calc
    _ ≤ (B^2)^p := Nat.pow_le_pow_left (by nlinarith : B+1 ≤ B^2) p
    _ = _ := by rw [← pow_mul]


theorem start_step {p x : ℕ} (hx : p ≤ x) : start x ^ p ≤ start (x+1) := by
  let u := 4^(x+15)*x
  have hlow : x ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have hl : p ≤ 2^u := hx.trans (hlow.trans Nat.lt_two_pow_self.le)
  have he : u+u ≤ 4^(x+1+15)*(x+1) := by
    rw [show x+1+15 = (x+15)+1 by omega,pow_succ,mul_assoc]
    change 4^(x+15)*x + 4^(x+15)*x ≤ _
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  change (2^(2^u))^p ≤ _
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^u * 2^u := Nat.mul_le_mul_left _ hl
    _ = 2^(u+u) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem transfer {p v d : ℕ} (hp : 0 < p) (hv : p+16 ≤ v) (hd : start (v+1) ≤ d) :
    ∃ x B : ℕ, v ≤ x ∧ start x ≤ B ∧ B^p ≤ d ∧ d ≤ B^(2*p) ∧
      (d:ℝ)^(gamma d / ((2:ℝ)^35*p)) ≤ (B:ℝ)^(power x) := by
  obtain ⟨y,hy,hl,hu⟩ := bracket hd
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have hxp : 16 ≤ x := by omega
  have hx : 2 ≤ start x := (by omega : 2 ≤ x).trans (above (by omega)).le
  obtain ⟨B,hB,hBp,hdB⟩ := scale hp hx ((start_step (by omega)).trans hl)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine ⟨x,B,by omega,hB,hBp,hdB,?_⟩
  let a := gamma d / ((2:ℝ)^35*p)
  have ha : 0 ≤ a := by unfold a gamma; positivity
  have hg := gamma_le (by omega : 16 ≤ x+1) hl hu
  have he : (2*p:ℕ)*a ≤ (power x:ℝ) := by
    rw [show x+1-16 = (x-16)+1 by omega,pow_succ (2:ℝ) (x-16)] at hg
    unfold a power
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_left hg hp'.le
    linarith only [ht]
  calc
    _ ≤ ((B:ℝ)^(2*p))^a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdB) ha
    _ = (B:ℝ)^((2*p:ℕ)*a) := by rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
    _ ≤ (B:ℝ)^(power x) := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hb he

/-- Any construction that consumes at most the p-th power of the degree
budget at each scale suffices. -/
def Embeds (M : ℕ → ℕ → Prop) (p : ℕ) : Prop :=
  ∀ {x B d : ℕ}, 16 ≤ x → start x ≤ B → B^p ≤ d → Odd d →
    ∃ n : ℕ, B^(power x) < n ∧ M d n

theorem rate_of_embeds {M : ℕ → ℕ → Prop} {p : ℕ} (hp : 0 < p) (hs : Embeds M p) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Odd d →
      ∃ n : ℕ, (d:ℝ)^(c*gamma d) < (n:ℝ) ∧ M d n := by
  let v := p+16
  have hb : 1 ≤ v+1 := by omega
  refine ⟨((2:ℝ)^35*p)⁻¹,by positivity,start (v+1),hb.trans (above hb).le,?_⟩
  intro d hd ho
  obtain ⟨x,B,hx,hB,hd',_,hr⟩ := transfer hp (le_rfl : p+16 ≤ v) hd
  obtain ⟨n,hn,hM⟩ := hs (by omega) hB hd' ho
  refine ⟨n,?_,hM⟩
  rw [← div_eq_inv_mul]
  exact hr.trans_lt (by exact_mod_cast hn)

theorem negative_of_embeds {M : ℕ → ℕ → Prop} {p : ℕ} (hp : 0 < p) (hs : Embeds M p)
    (C q : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Odd d →
      ∃ n : ℕ, C * (d:ℝ)^q < (n:ℝ) ∧ M d n := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  obtain ⟨t,ht⟩ := exists_nat_gt C
  let v := p+16+2*p*(k+1)
  have hv : p+16 ≤ v := by unfold v; omega
  have hb : 1 ≤ v+1 := by omega
  refine ⟨start (v+1)+t+1,by omega,?_⟩
  intro d hd ho
  obtain ⟨x,B,hx,hB,hd',hupper,_⟩ := transfer hp hv (by omega : start (v+1) ≤ d)
  have he : 2*p*(k+1) ≤ power x := by
    apply le_trans _ (Nat.lt_two_pow_self (n := x-16)).le
    unfold v at hx
    omega
  obtain ⟨n,hn,hM⟩ := hs (by omega) hB hd' ho
  have hc : C ≤ (d:ℝ) := ht.le.trans (by exact_mod_cast (by omega : t ≤ d))
  have hbase : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hpow : (d:ℝ)^q ≤ (d:ℝ)^k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hbase hk.le
  have hpos : 0 < B := (Nat.zero_lt_of_lt (above (by omega : 1 ≤ x))).trans_le hB
  have hi : d^(k+1) < n := by
    calc
      _ ≤ (B^(2*p))^(k+1) := Nat.pow_le_pow_left hupper _
      _ = B^(2*p*(k+1)) := (pow_mul _ _ _).symm
      _ ≤ B^(power x) := Nat.pow_le_pow_right hpos he
      _ < n := hn
  refine ⟨n,?_,hM⟩
  calc
    _ ≤ (d:ℝ)*(d:ℝ)^k := mul_le_mul hc hpow (by positivity) (by positivity)
    _ = (d:ℝ)^(k+1) := (pow_succ' _ _).symm
    _ < _ := by exact_mod_cast hi

end Thirteen.Tree
