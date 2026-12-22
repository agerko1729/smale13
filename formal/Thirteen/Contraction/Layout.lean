module

public import Thirteen.Contraction.Schedule
public import Thirteen.Boolean
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


variable {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
  (I : F → Finset V)

/-- One occurrence for each argument of each local truth table. -/
abbrev Occ := Σ f, ↥(I f)

abbrev idV (o : Occ I) : V := o.2

abbrev idF (o : Occ I) : F := o.1

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem occ_card : Fintype.card (Occ I) = ∑ f, (I f).card := by
  simp [Occ]

omit [Fintype V] [DecidableEq V] in
theorem count_f (f : F) : vol (idF I) f = (I f).card := by
  rw [vol, Finset.card_filter, Fintype.sum_sigma]
  simp [idF, apply_ite Finset.card]

omit [Fintype V] [DecidableEq F] in
theorem count_v (v : V) : vol (idV I) v = (Finset.univ.filter fun f => v ∈ I f).card := by
  rw [vol, Finset.card_filter, Fintype.sum_sigma, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp only [idV]
  rw [Finset.sum_coe_sort (I f) (fun a => if a = v then 1 else 0)]
  simp

variable {Q m : ℕ}
abbrev Name (Q m : ℕ) := Fin Q → Fin m
abbrev Mask (Q : ℕ) := Finset (Fin Q)

theorem projection (j : Fin Q) (g : Fin m) :
    vol (fun a : Name Q m => a j) g * m = m^Q := by
  have hh (g' : Fin m) : vol (fun a : Name Q m => a j) g' =
      vol (fun a : Name Q m => a j) g := by
    rw [vol, vol, Finset.card_filter, Finset.card_filter]
    apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin Q)) (Equiv.swap g' g))
    intro a
    change (if a j = g' then 1 else 0) = (if Equiv.swap g' g (a j) = g then 1 else 0)
    simp [Equiv.swap_apply_eq_iff]
  have e := vol_sum (fun a : Name Q m => a j)
  simpa [hh, mul_comm] using e


omit [DecidableEq V] in
theorem group_size (u : V → Name Q m) (N : ℕ) (hu : ∀ a, vol u a * m^Q ≤ 2*N)
    (j : Fin Q) (g : Fin m) :
    vol (fun i => u i j) g * m ≤ 2*N := by
  let p := fun a : Name Q m => a j
  have e : vol (p ∘ u) g * m^Q ≤ vol p g * (2*N) := by
    rw [← vol_comp]
    rw [Finset.sum_mul]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, vol] using
      (Finset.sum_le_sum (s := Finset.univ.filter fun a => p a = g) (fun a _ => hu a))
  have ep : vol p g * m = m^Q := projection j g
  have hp : 0 < m := Nat.zero_lt_of_lt g.isLt
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp Q)
  change (vol (p ∘ u) g * m) * m^Q ≤ 2*N*m^Q
  calc
    _ = (vol (p ∘ u) g * m^Q) * m := by ring
    _ ≤ (vol p g * (2*N)) * m := Nat.mul_le_mul_right _ e
    _ = _ := by rw [← ep]; ring

/-- Each slot in a box orients its two names independently on each coordinate. -/
abbrev Labels (Q m : ℕ) := Name Q m × Name Q m
abbrev Box (Q m b : ℕ) := Fin b × Labels Q m
abbrev Slot (Q m b : ℕ) := Box Q m b × Mask Q

def orient (x : Labels Q m) (s : Mask Q) : Labels Q m :=
  (fun j => if j ∈ s then x.2 j else x.1 j, fun j => if j ∈ s then x.1 j else x.2 j)

theorem orient_twice (x : Labels Q m) (s : Mask Q) :
    orient (orient x s) s = x := by
  ext j <;> by_cases h : j ∈ s <;> simp [orient, h]

theorem orient_cross (x : Labels Q m) (s t : Mask Q) (j : Fin Q)
    (h : ¬ (j ∈ s ↔ j ∈ t)) :
    (orient x s).2 j = (orient x t).1 j := by
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all [orient]

variable {b : ℕ}
def actual (slot : Slot Q m b) := orient slot.1.2 slot.2


/-- Embed every joint fiber into the available copy numbers and orientations. -/
theorem placement {O : Type} [Fintype O] (u : O → Labels Q m)
    (h : ∀ a, vol u a ≤ b * 2^Q) :
    ∃ e : O ↪ Slot Q m b, ∀ o, actual (e o) = u o := by
  let K := Fin b × Mask Q
  let H (a : Labels Q m) := {o : O // u o = a}
  have hl (a : Labels Q m) : Nonempty (H a ↪ K) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [H, K, Fintype.card_subtype, vol] using h a
  let f (a : Labels Q m) := Classical.choice (hl a)
  let k (o : O) : K := f (u o) ⟨o, rfl⟩
  let e (o : O) : Slot Q m b := (((k o).1, orient (u o) (k o).2), (k o).2)
  have he (o : O) : actual (e o) = u o := orient_twice _ _
  have hk (o : O) (a : Labels Q m) (ha : u o = a) : k o = f a ⟨o, ha⟩ := by
    subst a
    rfl
  have hinj : Function.Injective e := by
    intro x y hxy
    have hu : u x = u y := by rw [← he, ← he, hxy]
    have hs : k x = k y := congrArg (fun a : Slot Q m b => (a.1.1, a.2)) hxy
    rw [hk x _ hu, hk y _ rfl] at hs
    exact congrArg Subtype.val ((f (u y)).injective hs)
  exact ⟨⟨e,hinj⟩, he⟩


/-- Compatibility of slot names with factors and variables. -/
structure Layout (Q m b : ℕ) where
  variableName : V → Name Q m
  tableName : F → Name Q m
  place : Occ I ↪ Slot Q m b
  labels (o) : actual (place o) = (variableName (idV I o), tableName (idF I o))

abbrev threshold (C Q m : ℕ) := (C+2)*(m^Q)^5

theorem layout {N C : ℕ} (hm : 0 < m)
    (hn : threshold C Q m ≤ N) (hs : (m^Q)^2 * 2^Q ≤ N)
    {A : F → (V → Bool) → ℝ} (hi : SparseIncidence N C (threshold C Q m) V F I A) :
    ∃ (b : ℕ) (L : Layout I Q m b),
      Fintype.card (Box Q m b) * 2^Q ≤ (C+3)*N ∧
      ∀ j g, vol (fun v => L.variableName v j) g * m ≤ 2*N := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let P := m^Q
  have hp : Fintype.card (Name Q m) = P := by simp [P, Name]
  have hP : 0 < P := pow_pos hm _
  obtain ⟨u,z,hu,huz⟩ := schedule (U := Name Q m) (idV I) (idF I) N C
    (hp ▸ hn) hi.size (occ_card I ▸ hi.total)
    (by simpa only [count_v, hp] using hi.occ)
    (by simpa only [count_f, hp] using hi.scope)
  rw [hp] at hu huz
  let D := P^2 * 2^Q
  let b := (C+2)*N / D + 1
  have hl : (C+2)*N ≤ D*b :=
    (Nat.lt_mul_div_succ _ (show 0 < D by unfold D; positivity)).le
  have hr : D*b ≤ (C+3)*N := by
    change D ≤ N at hs
    dsimp only [b]
    nlinarith only [Nat.mul_div_le ((C+2)*N) D, hs]
  let uz (o : Occ I) := (u (idV I o), z (idF I o))
  obtain ⟨e,he⟩ := placement (b := b) uz (by
    rintro ⟨a,d⟩
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hP 2)
    calc
      _ ≤ (C+2)*N := huz a d
      _ ≤ D*b := hl
      _ = _ := by dsimp only [D]; ring)
  refine ⟨b, ⟨u,z,e,he⟩, ?_, group_size u N hu⟩
  rw [show Fintype.card (Box Q m b) * 2^Q = D*b by
    simp only [Box, Labels, Fintype.card_prod, Fintype.card_fin, hp, D]
    ring]
  exact hr

end
end Thirteen.Contraction
