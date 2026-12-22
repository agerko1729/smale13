module

public import Thirteen.Graph.Fourier
public import Thirteen.Graph.Convolution

@[expose] public section

namespace Thirteen.Graph
open scoped BigOperators

def modulus (M : ℕ) : ℕ := 2^(3*M)+1

instance (M : ℕ) : NeZero (modulus M) := ⟨by simp [modulus]⟩

abbrev Residue (M : ℕ) := ZMod (modulus M)

def root (M : ℕ) : Residue M := 2^6

theorem modulus_small (M : ℕ) : modulus M ≤ 2^(3*M+1) := by
  have h : 0 < 2^(3*M) := Nat.pow_pos (by decide)
  unfold modulus
  rw [pow_succ]
  omega

theorem root_half {M k : ℕ} (h : M = 2^(k+1)) :
    (root M) ^ (2^k) = -1 := by
  have he : 6 * 2^k = 3*M := by rw [h, pow_succ]; omega
  rw [root, ← pow_mul, he]
  apply eq_neg_of_add_eq_zero_left
  have hz := ZMod.natCast_self (modulus M)
  change (↑(2^(3*M)+1 : ℕ) : Residue M) = 0 at hz
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz

theorem root_full {M k : ℕ} (h : M = 2^(k+1)) :
    (root M) ^ M = 1 := by
  conv_lhs => arg 2; rw [h, pow_succ]
  rw [pow_mul, root_half h]
  ring

theorem period_unit {M k : ℕ} (h : M = 2^(k+1)) :
    IsUnit (M : Residue M) := by
  have hm : 0 < M := h ▸ Nat.pow_pos (by decide)
  have he : 3*M = (3*M-1)+1 := by omega
  have ho : Odd (modulus M) := by
    refine ⟨2^(3*M-1), ?_⟩
    unfold modulus
    conv_lhs => rw [he, pow_succ]
    omega
  have htwo : IsUnit (2 : Residue M) :=
    (ZMod.isUnit_iff_coprime 2 (modulus M)).mpr (Nat.coprime_two_left.mpr ho)
  have hc : (M : Residue M) = 2^(k+1) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : Residue M)) h
  rw [hc]
  exact htwo.pow _

theorem fourier_eval {A : Type*} [CommRing A] {M : ℕ} (w : A)
    (x : Fin M → A) (j : Fin M) :
    fourier w x j = eval (w^j.val) x := by
  unfold eval fourier
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val]

def castVec {M : ℕ} (x : Fin M → ℕ) : Fin M → Residue M :=
  fun i => (x i : Residue M)

theorem transform_square {M : ℕ} (x : Fin M → ℕ) (hx : padded x)
    (j : Fin M) :
    fourier (root M) (castVec (square x)) j =
        (fourier (root M) (castVec x) j)^2 := by
  have he : castVec (square x) = square (castVec x) := by
    funext i
    exact square_cast x i
  rw [he, fourier_eval, fourier_eval]
  exact eval_square _ _ (padded_cast hx)

/-- Pointwise squaring and the two forward transforms uniquely determine
    the ordinary integer coefficient array. -/
theorem recover_square {M k : ℕ} (hm : M = 2^(k+1)) (hm' : 4 ≤ M)
    (x y : Fin M → ℕ) (hx : padded x)
    (hx' : ∀ i, x i < 2^M) (hy : ∀ i, y i < modulus M)
    (he : ∀ j, fourier (root M) (castVec y) j = (fourier (root M) (castVec x) j)^2) :
    y = square x := by
  have he' : castVec y = castVec (square x) := by
    apply fourier_injective hm (root M) (root_half hm) (period_unit hm)
    funext j
    rw [he j, transform_square x hx j]
  funext j
  have hz := congrArg ZMod.val (congrFun he' j)
  have hs : square x j < modulus M := square_lt hm' x hx' j
  simpa only [castVec, ZMod.val_natCast_of_lt (hy j), ZMod.val_natCast_of_lt hs] using hz

end Thirteen.Graph
