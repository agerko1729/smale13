module

public import Thirteen.OneEven.LowerRep

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
set_option exponentiation.threshold 1024

private structure Cap (B a x : ℕ) : Prop where
  base : 2 ≤ B
  small : x ≤ B^a

namespace Cap
variable {B a b x y : ℕ}

private theorem lift (h : Cap B a x) (hab : a ≤ b) : Cap B b x :=
  ⟨h.base,h.small.trans (pow_le_pow_right₀ (by have := h.base; omega) hab)⟩

private theorem add (h : Cap B a x) (h' : Cap B b y) :
    Cap B (max a b + 1) (x+y) := by
  refine ⟨h.base,?_⟩
  rw [pow_succ]
  calc
    _ ≤ B^(max a b) + B^(max a b) :=
      add_le_add (h.lift (le_max_left _ _)).small (h'.lift (le_max_right _ _)).small
    _ ≤ _ := by rw [←mul_two]; exact Nat.mul_le_mul_left _ h.base

private theorem mul (h : Cap B a x) (h' : Cap B b y) : Cap B (a+b) (x*y) :=
  ⟨h.base,by rw [pow_add]; exact Nat.mul_le_mul h.small h'.small⟩

private theorem pow (h : Cap B a x) (p : ℕ) : Cap B (a*p) (x^p) :=
  ⟨h.base,by rw [pow_mul]; gcongr; exact h.small⟩

end Cap

def budget (m n : ℕ) := 101*(m+3)*(n+1)
theorem budget_large (m n : ℕ) : 300 ≤ budget m n := by
  unfold budget
  nlinarith

/-- A coarse polynomial budget suffices for the extra parity restriction. -/
theorem size_bound (m n : ℕ) : sizeD m n < (budget m n)^1016 := by
  let B := budget m n
  have hB : 300 ≤ B := budget_large _ _
  have hb : 2 ≤ B := by omega
  have h (x : ℕ) (hx : x ≤ B) : Cap B 1 x := ⟨hb,by simpa using hx⟩
  have h₁ := h 1 (by omega)
  have h₂ := h 2 (by omega)
  have h₄ := h 4 (by omega)
  have h₅ := h 5 (by omega)
  have h₁₀ := h 10 (by omega)
  have ht : Cap B 5 1000000000000 := ⟨hb,le_trans (by norm_num : 1000000000000 ≤ 300^5)
    (by gcongr)⟩
  have hm : Cap B 1 (2*m) := h _ (by unfold B budget; nlinarith)
  have hf : Cap B 1 (flat m) := h _ (by unfold B budget flat; nlinarith)
  have hs' : sites n+2 ≤ B := by unfold B budget sites; nlinarith
  have hs := h _ hs'
  have hr := h (sites n) (by omega)
  have hp : Cap B 7 (scale m n) := (ht.mul hf).mul hs
  have hN : Cap B 42 (totalScale m n) := hp.pow 6
  have hl : Cap B 16 (bellD (scale m n)) := ((hp.pow 2).add h₁).mul h₁₀
  have hd : Cap B 18 (shieldD (scale m n)) := h₂.mul (hl.add h₁₀)
  have hk : Cap B 21 (knotD m n) := hl.add (hs.mul (hf.mul hd))
  have hg : Cap B 23 (restD m n) := hr.mul (hf.mul hk)
  have hw : Cap B 24 (slotD m n) := hk.add hg
  have hn : Cap B 504 ((totalScale m n)^12) := hN.pow 12
  have hu : Cap B 1011 (dipD ((totalScale m n)^12)) := h₅.add (((hn.pow 2).add h₁).mul h₄)
  have hv : Cap B 87 (dipD (totalScale m n)) := h₅.add (((hN.pow 2).add h₁).mul h₄)
  have hh : Cap B 1012 (blendD (totalScale m n)) := hu.add hv
  have hj : Cap B 1014 (bodyD m n) := (h₂.add hg).add ((h₄.add (h₂.mul hg)).add hh)
  have hq : Cap B 1015 (sizeD m n) := hj.add (hw.add hm)
  change sizeD m n < B^1016
  have hx : B^1015 < B^1016 := pow_lt_pow_right₀ (by omega : 1 < B) (by decide : 1015 < 1016)
  exact hq.small.trans_lt hx

end Thirteen.Classic.OneEven
