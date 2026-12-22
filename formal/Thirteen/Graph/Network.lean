module

public import Thirteen.Graph.Fermat
public import Thirteen.Graph.Digits

@[expose] public section

namespace Thirteen.Graph
open scoped BigOperators

/-- Each side has a base row, one intermediate array and one Fourier array. -/
abbrev Symbols (r : ℕ) := Bool → Fin 3 → Fin (r*r) → ℕ

abbrev Line (r : ℕ) := Bool → Fin 3 → Fin r → ℕ

def row {r : ℕ} (x : Symbols r) (a : Fin r) : Line r :=
  fun b j i => x b j (merge a i)

def col {r : ℕ} (x : Symbols r) (a : Fin r) : Line r :=
  fun b j i => x b j (merge i a)

/-- One predicate uses only data in the indicated row and column. -/
structure Checks {r : ℕ} (a : Fin r) (R C : Line r) : Prop where
  input : ∀ i, R false 0 i < 2^(r*r)
  support : ∀ i, r*r ≤ (merge a i).val*2 → R false 0 i = 0
  output : ∀ i, R true 0 i < modulus (r*r)
  first : ∀ b i, (R b 1 i : Residue (r*r)) =
    ∑ h : Fin r, root (r*r) ^ (r*h.val*i.val) * (R b 0 h : Residue (r*r))
  second : ∀ b i, (R b 2 i : Residue (r*r)) =
    ∑ h : Fin r, root (r*r) ^ (h.val*(merge a i).val) * (C b 1 h : Residue (r*r))
  pointwise : ∀ i, (R true 2 i : Residue (r*r)) = (R false 2 i : Residue (r*r))^2

def Good {r : ℕ} (x : Symbols r) : Prop :=
  ∀ a, Checks a (row x a) (col x a)

theorem good_square {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    {x : Symbols r} (hx : Good x) :
    eval (2^(r*r)) (x true 0) = (eval (2^(r*r)) (x false 0))^2 := by
  have hi : ∀ i, x false 0 i < 2^(r*r) := by
    intro i
    obtain ⟨a,v,rfl⟩ := merge_surj i
    exact (hx a).input v
  have hp : padded (x false 0) := by
    intro i
    obtain ⟨a,v,rfl⟩ := merge_surj i
    exact (hx a).support v
  have ho : ∀ i, x true 0 i < modulus (r*r) := by
    intro i
    obtain ⟨a,v,rfl⟩ := merge_surj i
    exact (hx a).output v
  have hfirst (b : Bool) (a i : Fin r) :
      castVec (x b 1) (merge a i) = pass (root (r*r)) (castVec (x b 0)) a i :=
    (hx a).first b i
  have hsecond (b : Bool) (a i : Fin r) :
      castVec (x b 2) (merge a i) =
        fourier (root (r*r)) (castVec (x b 0)) (merge a i) := by
    rw [radix _ (root_full hm)]
    simp_rw [← hfirst]
    exact (hx a).second b i
  have he (i : Fin (r*r)) :
      fourier (root (r*r)) (castVec (x true 0)) i =
        (fourier (root (r*r)) (castVec (x false 0)) i)^2 := by
    obtain ⟨a,v,rfl⟩ := merge_surj i
    rw [← hsecond, ← hsecond]
    exact (hx a).pointwise v
  rw [recover_square hm hm' _ _ hp hi ho he, eval_square _ _ hp]

/-- Build a witness using canonical residue representatives. -/
def stages {r : ℕ} (y : Fin (r*r) → ℕ) (t : Fin 3) (i : Fin (r*r)) : ℕ :=
  if t = 0 then y i else if t = 1 then
    (pass (root (r*r)) (castVec y) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1).val
  else (fourier (root (r*r)) (castVec y) i).val

@[simp] theorem stages_zero {r : ℕ} (y : Fin (r*r) → ℕ) : stages y 0 = y := by
  funext i
  simp [stages]

@[simp] theorem stages_one {r : ℕ} (y : Fin (r*r) → ℕ) (a i : Fin r) :
    (stages y 1 (merge a i) : Residue (r*r)) = pass (root (r*r)) (castVec y) a i := by
  simp [stages, merge]

@[simp] theorem stages_two {r : ℕ} (y : Fin (r*r) → ℕ) (i : Fin (r*r)) :
    (stages y 2 i : Residue (r*r)) = fourier (root (r*r)) (castVec y) i := by
  simp [stages]

theorem stages_small {r : ℕ} (y : Fin (r*r) → ℕ) (hy : ∀ i, y i < modulus (r*r))
    (j : Fin 3) (i : Fin (r*r)) : stages y j i < modulus (r*r) := by
  unfold stages
  split
  · exact hy i
  split <;> exact ZMod.val_lt _

theorem symbols_exist {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (ht : t < 2^((r*r)*((r*r)/2))) :
    ∃ x : Symbols r, Good x ∧ (∀ b j i, x b j i < 2^(3*(r*r)+1)) ∧
      eval (2^(r*r)) (x false 0) = t := by
  obtain ⟨y, hy, hp, he⟩ := padded_digits ht
  let sides (b : Bool) : Fin (r*r) → ℕ := if b then square y else y
  have hs (b : Bool) (i : Fin (r*r)) : sides b i < modulus (r*r) := by
    cases b
    · have he' : 2^(r*r) ≤ 2^(3*(r*r)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le (hy i) (by unfold modulus; omega)
    · exact square_lt hm' y hy i
  let x : Symbols r := fun b => stages (sides b)
  refine ⟨x, ?_, fun b j i => lt_of_lt_of_le (stages_small _ (hs b) j i) (modulus_small _), ?_⟩
  · intro a
    constructor
    · simpa [row, x, sides] using (fun i : Fin r => hy (merge a i))
    · simpa [row, x, sides] using (fun i : Fin r => hp (merge a i))
    · simpa [row, x] using (fun i : Fin r => hs true (merge a i))
    · intro b i
      simp only [row, x, stages_one, stages_zero]
      rfl
    · intro b i
      simp only [row, col, x, stages_one, stages_two]
      exact radix _ (root_full hm) _ _ _
    · intro i
      simp only [row, x, stages_two]
      exact transform_square y hp (merge a i)
  · simpa [x, sides] using he

end Thirteen.Graph
