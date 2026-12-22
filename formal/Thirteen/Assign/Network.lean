module

public import Thirteen.Assign.Route
public import Thirteen.Boson.Embed
public import Thirteen.Recurse.Data

@[expose] public section

noncomputable section
namespace Thirteen.Assign
open scoped BigOperators
open Contraction Clique

/-- The channel capacities are the same at every ordered pair. -/
def weights (n K : ℕ) : Weights (Fin K) Bool := fun _ _ _ => (32*n/(K*K)+2)^2

theorem energy {n K : ℕ} (hK : K^2 ≤ n) :
    Clique.energy (weights n K) * K^2 ≤ 4096*n*n := by
  have ht : (32*n/(K*K)+2)*(K*K) ≤ 34*n := by
    rw [add_mul]
    have h := Nat.div_mul_le_self (32*n) (K*K)
    rw [pow_two] at hK
    omega
  have he : Clique.energy (weights n K) = K*(K*(2*(32*n/(K*K)+2)^2)) := by
    simp [Clique.energy,weights]
  calc
    _ = 2*((32*n/(K*K)+2)*(K*K))^2 := by rw [he]; ring
    _ ≤ 2*(34*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)
    _ ≤ _ := by nlinarith

variable {V F U : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq U]
  {S : U → Type} (p : V → U) (q : F → U) (u : (V → Bool) → ((i : U) → S i))
  (A : F → (V → Bool) → ℝ) (c b : V → ℝ) {Z : ℝ → Prop}

theorem leaf (hz : ∀ x, Z (slope b x)) (i : U) (v : S i) :
    Recurse.Computed Z 0 (Fintype.card (Part p i)) (table p q u A c b i v) := by
  let a (y : Part p i) := entry p q u A i v (expand p i y) * scale c (expand p i y)
  let d (y : Part p i) := slope b (expand p i y)
  have h := Recurse.Computed.leaf a d (fun y => hz (expand p i y))
  have he : table p q u A c b i v = (fun s => ∑ y, a y * Real.exp (d y * s)) := by
    funext s
    simp only [table,mono_exp,a,d,mul_assoc]
  rw [he]
  exact h

/-- Compress the original check sum into one clique with two channels per pair. -/
theorem network [DecidableEq F] {n K : ℕ} (hk : 0 < K) (hn : 3*K^5 ≤ n)
    (I : F → Finset V) (hI : SparseIncidence n 1 (3*K^5) V F I A)
    (hz : ∀ x, Z (slope b x)) :
    ∃ T : Tables (weights n K), value (weights n K) T = weighted V F A c b ∧
      ∀ i v, Recurse.Computed Z 0 (2^(32*n/K+1)) (T i v) := by
  have : Nonempty (Fin K) := ⟨⟨0,hk⟩⟩
  obtain ⟨f,g,hf,hg⟩ := balance (U := Fin K) I (by simpa using hn) (A := A) (by simpa using hI)
  simp only [Fintype.card_fin] at hf hg
  have ht (i j : Fin K) (e : Bool) :
      Fintype.card (Packet I f g i j) ≤ Fintype.card (Nat.Partition (weights n K i j e)) := by
    apply (hg i j).trans
    change 2^(3*n/K^2) ≤ Fintype.card (Nat.Partition ((32*n/(K*K)+2)^2))
    rw [pow_two K]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))).trans (Boson.embed _)
  let C : Code I f g (weights n K) := fun i j e =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (ht i j e))
  refine ⟨table f g (tag C) A c b,route C A hI.depends c b,fun i v => ?_⟩
  apply (leaf f g (tag C) A c b hz i v).mono
  refine (hf i).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hh : 2*n/K ≤ 32*n/K := Nat.div_le_div_right (by omega)
  omega

end Thirteen.Assign
