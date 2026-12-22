module

public import Thirteen.Gaussian.Separate
public import Thirteen.Alphabet.Size

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Contraction (restrict)

theorem clear {W : Type} [Fintype W] (f : W → ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∃ g : W → ℤ, ∀ i, (g i : ℚ) = b*f i := by
  let b := ∏ i, (f i).den
  have hp : 0 < b := Finset.prod_pos (fun i _ => (f i).den_pos)
  have hd (i : W) : ∃ t : ℤ, (t:ℚ) = b*f i := by
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun u => (f u).den) (Finset.mem_univ i)
    change b = (f i).den*a at ha
    refine ⟨(a:ℤ)*(f i).num,?_⟩
    rw [ha,Int.cast_mul,Int.cast_natCast,Nat.cast_mul, mul_comm ((f i).den:ℚ),mul_assoc]
    congr 1
    exact (Rat.den_mul_eq_num _).symm
  choose g hg using hd
  exact ⟨b,hp,g,hg⟩

theorem clear_separate {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] {k m : ℕ}
    (P : Fin k → V → Fin m) (L : Fin k → Fin m → (V → Bool) → ℚ)
    (A : F → (V → Bool) → ℤ)
    (ha : ∀ x, (∏ f, (A f x : ℚ)) = ∑ i, ∏ g, L i g (restrict (P i) g x)) :
    ∃ a : ℕ, 0 < a ∧ ∃ Y : Fin k → Fin m → (V → Bool) → ℤ,
      ∀ x, (a:ℤ)*(∏ f, A f x) = ∑ i, ∏ g, Y i g (restrict (P i) g x) := by
  obtain ⟨b,hb,y,hy⟩ := clear (fun z : Fin k × Fin m × (V → Bool) => L z.1 z.2.1 z.2.2)
  refine ⟨b^m,by positivity,fun i g x => y (i,g,x),fun x => ?_⟩
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_sum,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,
    hy,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,←Finset.mul_sum,ha]

end
end Thirteen.Gaussian
