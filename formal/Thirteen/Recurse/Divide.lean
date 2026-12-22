module

public import Thirteen.Recurse.Joint

@[expose] public section

noncomputable section
namespace Thirteen.Recurse
open Set Filter Topology
open scoped NNReal

open scoped BigOperators
open Contraction
variable {V G : Type} [Fintype V] [DecidableEq G] (p : V → G) (g : G)

theorem slope_expand (d : V → ℝ) (x : Part p g) :
    slope (d ∘ Subtype.val) x = slope d (expand p g x) := by
  let S := Finset.univ.filter (fun v => p v = g)
  let f := fun v => if expand p g x v then d v else 0
  have hh : ∑ v ∈ S, f v = ∑ v, f v := Finset.sum_subset (Finset.subset_univ _) (by
    intro i _ hi
    simp [S] at hi
    simp [f,expand,hi])
  change _ = ∑ v, f v
  rw [← hh,Finset.sum_subtype S (show ∀ v, v ∈ S ↔ p v = g by simp [S]) f]
  unfold slope
  apply Finset.sum_congr rfl
  intro i _
  simp [f,expand,i.2]

theorem mono_expand (c d : V → ℝ) (x : Part p g) (s : ℝ) :
    mono (c ∘ Subtype.val) (d ∘ Subtype.val) x s = mono c d (expand p g x) s := by
  let S := Finset.univ.filter (fun v => p v = g)
  let f := fun v => if expand p g x v then c v * Real.exp (d v*s) else 1
  have hh : ∏ v ∈ S, f v = ∏ v, f v := Finset.prod_subset (Finset.subset_univ _) (by
    intro i _ hi
    simp [S] at hi
    simp [f,expand,hi])
  change _ = ∏ v, f v
  rw [← hh,Finset.prod_subtype S (show ∀ v, v ∈ S ↔ p v = g by simp [S]) f]
  unfold mono
  apply Finset.prod_congr rfl
  intro i _
  simp [f,expand,i.2]

variable [DecidableEq V] [Fintype G] {F : Type} [Fintype F]

theorem split_weight (A : G → F → (V → Bool) → ℝ) (c d : V → ℝ) (s : ℝ) :
    ∑ x : V → Bool, (∏ g, ∏ f, A g f (restrict p g x)) * mono c d x s =
      ∏ g, weighted {v // p v = g} F (fun f x => A g f (expand p g x))
        (c ∘ Subtype.val) (d ∘ Subtype.val) s := by
  have hh := separate_sum p (fun g x => (∏ f, A g f x) * mono c d x s)
  simp only [Finset.prod_mul_distrib,← mono_sep,← mono_expand] at hh
  exact hh

end Thirteen.Recurse
