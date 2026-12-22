module

public import Thirteen.Boson.Recurrence
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Thirteen.Boson
section


theorem K_mono {i j : ℕ} (h : i ≤ j) : K i ≤ K j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem K_large (x : ℕ) : (2^x)^4 ≤ K (2*x) := by
  have h : 4*x ≤ 2^(2*x) := by
    induction x with
    | zero => decide
    | succ x ih =>
      rw [Nat.mul_succ 2,pow_add]
      by_cases h0 : x = 0
      · subst x; decide
      · omega
  rw [K,←pow_mul,Nat.mul_comm x 4]
  exact Nat.pow_le_pow_right (by decide) h

theorem sqrt_scale {u v W k : ℕ} (h : k*k*u ≤ v) :
    k*Nat.sqrt (u*W) ≤ Nat.sqrt (v*W) := by
  apply Nat.le_sqrt.mpr
  calc
    _ = (k*k) * (Nat.sqrt (u*W)*Nat.sqrt (u*W)) := by ring
    _ ≤ (k*k)*(u*W) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right W h

theorem step_le {j a M x : ℕ} (W H : ℕ) (hj : 2*x ≤ j) (ha : a ≤ M) :
    ((H+1)*a + Nat.sqrt (a/K j*W))*(2^x)^2 ≤ (H+1)*M*(2^x)^2 + Nat.sqrt (M*W) := by
  have hl : (2^x)^2 * (2^x)^2 ≤ K j := by
    rw [←pow_add]
    exact (K_large x).trans (K_mono hj)
  have hh := (Nat.mul_le_mul_right (a/K j) hl).trans ((Nat.mul_div_le a (K j)).trans ha)
  rw [add_mul,mul_comm (Nat.sqrt _)]
  exact add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)) (sqrt_scale hh)


def slack (x : ℕ) := 2^(x+1)-1

theorem slack_succ (x : ℕ) : slack (x+1) = 2*slack x + 1 := by
  unfold slack
  rw [pow_succ]
  have : 0 < 2^(x+1) := Nat.pow_pos (by decide)
  omega

/-- Two successive halvings allow an exact square-root contraction by two.
The increasing slack accommodates the series of smaller crossing costs. -/
theorem budget_aux (W H x M : ℕ) :
    cost W H (2*x) M * (2^x)^2 ≤
      192*((H+1)*M*(2^x)^2 + slack x*Nat.sqrt (M*W)) := by
  induction x generalizing M with
  | zero =>
    have h : M ≤ (H+1)*M := Nat.le_mul_of_pos_left _ (by omega)
    simp [slack, cost]
    omega
  | succ x ih =>
    let n := M/2/2
    let l := (2^x)^2
    have hn : 4*n ≤ M := by unfold n; omega
    have hc : cost W H (2*x) n * l * 4 ≤
        192*((H+1)*M*l + (2*slack x)*Nat.sqrt (M*W)) := by
      calc
        _ ≤ 192*((H+1)*n*l + slack x*Nat.sqrt (n*W))*4 :=
          Nat.mul_le_mul_right _ (ih n)
        _ = 192*((H+1)*(4*n)*l + (2*slack x)*(2*Nat.sqrt (n*W))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
          (Nat.mul_le_mul_left _ (sqrt_scale (k := 2) hn)))
    have hd := step_le (x := x) W H (show 2*x ≤ 2*x by omega) (show M/2 ≤ M by omega)
    have he := step_le (x := x) W H (show 2*x ≤ 2*x+1 by omega) (le_refl M)
    have hi : (2^(x+1))^2 = l*4 := by unfold l; rw [pow_succ (2:ℕ) x]; ring
    rw [Nat.mul_succ,cost,cost,hi,slack_succ]
    calc
      _ = cost W H (2*x) n*l*4 + 96*(((H+1)*(M/2)+Nat.sqrt (M/2/K (2*x)*W))*l)
          + 96*(((H+1)*M+Nat.sqrt (M/K (2*x+1)*W))*l) := by unfold n; ring
      _ ≤ 192*((H+1)*M*l+(2*slack x)*Nat.sqrt (M*W)) +
           96*((H+1)*M*l+Nat.sqrt (M*W)) + 96*((H+1)*M*l+Nat.sqrt (M*W)) :=
        add_le_add (add_le_add hc (Nat.mul_le_mul_left _ hd)) (Nat.mul_le_mul_left _ he)
      _ = 192*((H+1)*M*(l*2)+(2*slack x+1)*Nat.sqrt (M*W)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)

theorem budget (W H x M : ℕ) :
    cost W H (2*x) M * 2^x ≤ 4096*((H+1)*M*2^x + Nat.sqrt (M*W)) := by
  have hs : slack x ≤ 2^x*2 := by unfold slack; rw [pow_succ]; omega
  have hh : cost W H (2*x) M * 2^x * 2^x ≤
       4096*((H+1)*M*2^x + Nat.sqrt (M*W))*2^x := by
    calc
      _ = cost W H (2*x) M * (2^x)^2 := by ring
      _ ≤ _ := budget_aux W H x M
      _ ≤ 192*((H+1)*M*(2^x)^2 + 2^x*2*Nat.sqrt (M*W)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
      _ = (192*((H+1)*M*2^x) + 384*Nat.sqrt (M*W))*2^x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by decide))

end
end Thirteen.Boson
