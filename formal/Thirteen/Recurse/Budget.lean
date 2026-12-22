module

public import Thirteen.Recurse.Data

@[expose] public section

noncomputable section
namespace Thirteen.Recurse

open scoped BigOperators
open Contraction Alphabet

def budget (x r n : ℕ) := (2*n+n*2^(x-r))*x

theorem budget_step {x r n : ℕ} (hr : r < x) :
    n*x + budget x r (n/2) ≤ budget x (r+1) n := by
  unfold budget
  rw [show x-r = x-(r+1)+1 by omega,pow_succ,← add_mul]
  apply Nat.mul_le_mul_right
  have h : 2*(n/2) ≤ n := by omega
  calc
    _ = n + 2*(n/2) + 2*(n/2)*2^(x-(r+1)) := by ring
    _ ≤ n + n + n*2^(x-(r+1)) := by gcongr
    _ = _ := by ring

def Can (Z : ℝ → Prop) (x r n J : ℕ) : Prop :=
  ∀ {V U F : Type} [Fintype U] [DecidableEq U] [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (p : Pack V U x) (I : F → Finset U) (A : F → (V → Bool) → ℝ),
    Small n J I → (∀ f y z, (∀ v, p.block v ∈ I f → y v = z v) → A f y = A f z) →
    ∀ (c d : V → ℝ), (∀ y, Z (slope d y)) →
      ∃ k : ℕ, 0 < k ∧ k^(2^x) ≤ 2^(budget x r n) ∧ Computed Z r k (weighted V F A c d)

theorem can_zero (Z : ℝ → Prop) (x n J : ℕ) : Can Z x 0 n J := by
  intro V U F _ _ _ _ _ _ p I A hs _ c d hz
  have hk : Fintype.card V ≤ n*x := by
    have := Fintype.card_le_of_injective _ p.inject
    rw [Fintype.card_prod,Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_right _ hs.size)
  let C := fun y => (∏ f, A f y) * scale c y
  let b := slope d
  have he : weighted V F A c d = fun s => ∑ y, C y * Real.exp (b y*s) := by
    funext s
    change ∑ y, (∏ f, A f y) * mono c d y s = _
    simp only [C,b,mono_exp,mul_assoc]
  refine ⟨Fintype.card (V → Bool),Fintype.card_pos,?_,he.symm ▸ Computed.leaf C b hz⟩
  rw [Fintype.card_fun,Fintype.card_bool,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (n*x)*2^x := Nat.mul_le_mul_right _ hk
    _ = (n*2^x)*x := by ring
    _ ≤ budget x 0 n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem join {U : Type} [Fintype U] [Nonempty U] {Z : ℝ → Prop} {r x n : ℕ}
    (hr : r < x) (hc : (Fintype.card U)^(2^x) ≤ 2^(n*x)) (a : U → ℝ) (f : U → Fin 64 → ℝ → ℝ)
    (hh : ∀ i g, ∃ k : ℕ, 0 < k ∧ k^(2^x) ≤ 2^(budget x r (n/2)) ∧ Computed Z r k (f i g)) :
    ∃ k : ℕ, 0 < k ∧ k^(2^x) ≤ 2^(budget x (r+1) n) ∧
      Computed Z (r+1) k (fun s => ∑ i, a i * ∏ g, f i g s) := by
  choose k hk hl he using hh
  obtain ⟨⟨i₀,g₀⟩,hm⟩ := Finite.exists_max (fun q : U × Fin 64 => k q.1 q.2)
  let K := k i₀ g₀
  let F := fun i g s => (if g = 0 then a i else 1) * f i g s
  have hF (i : U) (g : Fin 64) : Computed Z r K (F i g) :=
    ((he i g).mono (hm (i,g))).scale _
  have h := Computed.node F hF
  refine ⟨Fintype.card U * K,mul_pos Fintype.card_pos (hk _ _),?_,?_⟩
  · rw [mul_pow]
    calc
      _ ≤ 2^(n*x)*2^(budget x r (n/2)) := Nat.mul_le_mul hc (hl _ _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (budget_step hr)
  · simp only [F,Finset.prod_mul_distrib] at h
    simpa using h

end Thirteen.Recurse
