module

public import Thirteen.Contraction.Scheme
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


instance tagType (Q m b E : ℕ) : Fintype (Tag Q m b E) := by
  have : Fintype (Box Q m b) := inferInstance
  have : DecidableEq (Box Q m b) := inferInstance
  unfold Tag
  infer_instance

theorem tag_card (Q m b E : ℕ) :
    Fintype.card (Fin m → Tag Q m b E) =
      (2^Q+1)^(2*E*Fintype.card (Box Q m b)*m) := by
  simp [Tag, pow_mul]

theorem profile_bound {Q m R D N u C b E : ℕ} (hr : 0 < R) (hd : 0 < D)
    (heq : Q = D*R) (hscale : 12*D^3*m*(C+3)*u ≤ R)
    (he : E*R^4 ≤ 3*Q^2*2^Q)
    (hb : Fintype.card (Box Q m b)*2^Q ≤ (C+3)*N) :
    Fintype.card (Fin m → Tag Q m b E)^u ≤ 2^N := by
  let B := Fintype.card (Box Q m b)
  have hq : Q+1 ≤ 2*Q := by have hh := mul_pos hd hr; omega
  have h : (Q+1)*(2*E*B*m)*u ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr 4)
    calc
      _ = (Q+1)*2*(E*R^4)*B*m*u := by ring
      _ ≤ (2*Q)*2*(3*Q^2*2^Q)*B*m*u := by gcongr
      _ = 12*Q^3*(B*2^Q)*m*u := by ring
      _ ≤ 12*Q^3*((C+3)*N)*m*u := by gcongr
      _ = N * R^3 * (12*D^3*m*(C+3)*u) := by rw [heq]; ring
      _ ≤ N * R^3 * R := Nat.mul_le_mul_left _ hscale
      _ = _ := by ring
  rw [tag_card, ← pow_mul]
  calc
    _ ≤ (2^(Q+1))^(2*E*B*m*u) := by
      apply Nat.pow_le_pow_left
      rw [pow_succ]
      have : 0 < 2^Q := by positivity
      omega
    _ = 2^((Q+1)*(2*E*B*m)*u) := by rw [← pow_mul, ← mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem eventual (u Q C R m : ℕ) :
    ∃ n₀ : ℕ, ∀ N ≥ n₀, (Q * (C*N*R+1) * 4^m)^u ≤ 2^N := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (u+1)
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1)
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 h
  let B := Q*(C*R+1)*4^m
  refine ⟨n+B^u+1, fun N hN => ?_⟩
  have hh := hn N (by omega)
  simp at hh
  calc
    _ ≤ (B*N)^u := by
      apply Nat.pow_le_pow_left
      rw [show B*N = Q*(C*N*R+N)*4^m by unfold B; ring]
      gcongr
      omega
    _ ≤ N^(u+1) := by
      rw [mul_pow, pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^N := by exact_mod_cast hh

theorem combine {a b c d p N : ℕ}
    (ha : a^(4*p) ≤ 2^N) (hb : b^(4*p) ≤ 2^N)
    (hc : c^(4*p) ≤ 2^N) (hd : d^(4*p) ≤ 2^N) :
    (a*b*c*d)^p ≤ 2^N := by
  apply (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp
  rw [← pow_mul, mul_comm p, mul_pow, mul_pow, mul_pow]
  calc
    _ ≤ 2^N * 2^N * 2^N * 2^N := by gcongr
    _ = _ := by ring


theorem group_bound {m N u : ℕ} (h : 2*u ≤ m) :
    (2^(2*N/m))^u ≤ 2^N := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hl := Nat.mul_le_mul_left (2*N/m) h
  have hr := Nat.div_mul_le_self (2*N) m
  nlinarith only [hl, hr]

end
end Thirteen.Contraction
