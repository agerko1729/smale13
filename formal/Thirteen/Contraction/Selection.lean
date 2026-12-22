module

public import Thirteen.Contraction.Expansion

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators


theorem selectors_total {O : Type} [Fintype O] [DecidableEq O] (m : ℕ) (a : ℝ) :
    ∑ e : O → Option (Fin m), a^(active e) = (1+m*a)^(Fintype.card O) := by
  simp_rw [← active_prod]
  rw [← Fintype.prod_sum (fun (_ : O) (l : Option (Fin m)) => if l ≠ none then a else 1)]
  simp [Fintype.sum_option]

theorem selectors_bound {O : Type} [Fintype O] [DecidableEq O]
    (m q : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((low O m q).card : ℝ) * a^q ≤ (1+m*a)^(Fintype.card O) := by
  calc
    _ = ∑ _ ∈ low O m q, a^q := by simp
    _ ≤ ∑ e ∈ low O m q, a^(active e) := by
      refine Finset.sum_le_sum fun e he => ?_
      exact pow_le_pow_of_le_one ha ha' (Finset.mem_filter.mp he).2
    _ ≤ ∑ e : O → Option (Fin m), a^(active e) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg ha _)
    _ = _ := selectors_total m a

theorem chord_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1 + (2^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (1+(2^k-1)*x)*(1+x) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by
        have ha : 0 ≤ ((2:ℝ)^k-1)*x*(1-x) :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hx)
            (sub_nonneg.mpr hx')
        rw [pow_succ]
        nlinarith only [ha]

theorem small_parameter (m K : ℕ) :
    ∃ d : ℕ, (1 + (m:ℝ)*((2:ℝ)^d)⁻¹)^K ≤ 2 := by
  let d := 2^K * m
  refine ⟨d, ?_⟩
  let x := (m:ℝ)*((2:ℝ)^d)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hd : (2:ℝ)^K * m ≤ 2^d := by
    exact_mod_cast (show 2^K * m ≤ 2^d from Nat.lt_two_pow_self.le)
  have hk : 1 ≤ (2:ℝ)^K := one_le_pow₀ (by norm_num)
  have hh : (2:ℝ)^K * x ≤ 1 := by
    unfold x
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hd
  have hx' : x ≤ 1 := (le_mul_of_one_le_left hx hk).trans hh
  exact (chord_bound x hx hx' K).trans (by linarith)

/-- Small incidence subsets with a fixed number of colors have arbitrarily
    small exponential rate in the ambient budget. -/
theorem selection (p m C : ℕ) : ∃ D : ℕ, 0 < D ∧
    ∀ (O : Type) [Fintype O] [DecidableEq O] (N q : ℕ),
      Fintype.card O ≤ C*N → q*D ≤ C*N → (low O m q).card^p ≤ 2^N := by
  obtain ⟨d,hd⟩ := small_parameter m (C*(p*2))
  refine ⟨(C+1)*(d*(p*2)+1), by positivity, ?_⟩
  intro O _ _ N q hO hq
  have hq' : d*q*(p*2) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C+1 by omega)
    calc
      (C+1) * (d*q*(p*2)) = q*((C+1)*(d*(p*2))) := by ring
      _ ≤ q*((C+1)*(d*(p*2)+1)) := by gcongr; omega
      _ ≤ C*N := hq
      _ ≤ (C+1)*N := by gcongr; omega
  let a := ((2:ℝ)^d)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let b := 1+(m:ℝ)*a
  have hb : 1 ≤ b := by
    have h : 0 ≤ (m:ℝ)*a := by positivity
    unfold b
    linarith
  let L := (low O m q).card
  have hL : (L : ℝ) ≤ b^(Fintype.card O) * 2^(d*q) := by
    have hh := selectors_bound (O := O) m q a ha.le ha'
    change (L:ℝ)*a^q ≤ b^(Fintype.card O) at hh
    rw [show a^q = ((2:ℝ)^(d*q))⁻¹ by rw [pow_mul, ← inv_pow]] at hh
    exact (div_le_iff₀ (by positivity)).mp (by simpa only [div_eq_mul_inv] using hh)
  have ho : Fintype.card O * (p*2) ≤ C*(p*2)*N := by
    calc
      _ ≤ C*N*(p*2) := Nat.mul_le_mul_right _ hO
      _ = _ := by ring
  have hf : ((L : ℝ)^p)^2 ≤ ((2:ℝ)^N)^2 := by
    calc
      _ = (L:ℝ)^(p*2) := (pow_mul _ _ _).symm
      _ ≤ (b^(Fintype.card O) * 2^(d*q))^(p*2) :=
        pow_le_pow_left₀ (by positivity) hL _
      _ = b^(Fintype.card O * (p*2)) * 2^(d*q*(p*2)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ b^(C*(p*2)*N) * 2^N :=
        mul_le_mul (pow_le_pow_right₀ hb ho) (pow_le_pow_right₀ (by norm_num) hq')
          (by positivity) (by positivity)
      _ ≤ ((2 : ℝ)^N)^2 := by
        rw [pow_mul b (C*(p*2)) N, pow_two]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
  have hp : (L:ℝ)^p ≤ (2:ℝ)^N :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hf
  exact_mod_cast hp

end Thirteen.Contraction
