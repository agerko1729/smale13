module

public import Thirteen.Contraction.Layout

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq V] [DecidableEq G]
  (p : V → G)

/-- Partial assignments are zero outside the group. -/
def restrict (g : G) (x : V → Bool) (v : V) : Bool :=
  if p v = g then x v else false

abbrev Part (g : G) := {v // p v = g} → Bool

def expand (g : G) (x : Part p g) (v : V) : Bool :=
  if h : p v = g then x ⟨v,h⟩ else false

def parts : (V → Bool) ≃ (∀ g, Part p g) where
  toFun x _ v := x v
  invFun x v := x (p v) ⟨v,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    ext g ⟨v,h⟩
    subst g
    rfl

omit [Fintype V] [Fintype G] [DecidableEq V] in
theorem expand_parts (g : G) (x : V → Bool) :
    expand p g (parts p x g) = restrict p g x := by
  ext v
  simp [expand, parts, restrict]

omit [Fintype G] in
theorem card_part (g : G) :
    Fintype.card (Part p g) = 2^(vol p g) := by
  simp [Part, Fintype.card_subtype, vol]


theorem separate_sum (L : G → (V → Bool) → ℝ) :
    ∑ x, ∏ g, L g (restrict p g x) = ∏ g, ∑ x : Part p g, L g (expand p g x) := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (parts p)
  simp [expand_parts]

/-- A profile can be guessed in advance and verified independently in each group. -/
theorem profile_product {T : Type} [Fintype T] [DecidableEq T]
    (tag : G → T) (L : (G → T) → G → ℝ) :
    (∏ g, L tag g) = ∑ w : G → T, ∏ g, if tag g = w g then L w g else 0 := by
  symm
  rw [Finset.sum_eq_single tag]
  · simp
  · intro w _ hw
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hw
    exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hg.symm])
  · simp

/-- Pad an exponential sum to common length. -/
theorem pad {U : Type} [Fintype U] (c b : U → ℝ) {t : ℕ}
    (ht : Fintype.card U ≤ t) :
    ∃ a d : Fin t → ℝ, ∀ s, ∑ u, c u * Real.exp (b u * s) =
      ∑ i, a i * Real.exp (d i * s) := by
  classical
  let e : U ↪ Fin t := Classical.choice
    (Function.Embedding.nonempty_of_card_le (β := Fin t) (by simpa using ht))
  let add (c : U → ℝ) (i : Fin t) := ∑ u, if e u = i then c u else 0
  have he (u : U) : add b (e u) = b u := by simp [add, e.injective.eq_iff]
  refine ⟨add c, add b, fun s => ?_⟩
  simp only [show add c = fun i => ∑ u, if e u = i then c u else 0 from rfl,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [he]


/-- The weight of an assignment restricted to one group is a single exponential. -/
def scale (c : V → ℝ) (x : V → Bool) := ∏ v, if x v then c v else 1
def slope (b : V → ℝ) (x : V → Bool) := ∑ v, if x v then b v else 0
def mono (c b : V → ℝ) (x : V → Bool) (s : ℝ) :=
  ∏ v, if x v then c v * Real.exp (b v * s) else 1

omit [DecidableEq V] in
theorem mono_exp (c b : V → ℝ) (x : V → Bool) (s : ℝ) :
    mono c b x s = scale c x * Real.exp (slope b x * s) := by
  simp only [mono, scale, slope, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : x v <;> simp [h]

omit [DecidableEq V] in
theorem mono_sep (c b : V → ℝ) (x : V → Bool) (s : ℝ) :
    mono c b x s = ∏ g, mono c b (restrict p g x) s := by
  unfold mono
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  rw [Finset.prod_eq_single (p v)]
  · simp [restrict]
  · intro g _ h
    simp [restrict, h.symm]
  · simp

theorem separate_weight (L : G → (V → Bool) → ℝ) (c b : V → ℝ) {t : ℕ}
    (ht : ∀ g, 2^(vol p g) ≤ t) :
    ∃ a d : G → Fin t → ℝ, ∀ s,
      (∑ x, (∏ g, L g (restrict p g x)) * mono c b x s) =
        ∏ g, ∑ i, a g i * Real.exp (d g i * s) := by
  have h (g : G) := pad
    (fun x : Part p g => L g (expand p g x) * scale c (expand p g x))
    (fun x : Part p g => slope b (expand p g x)) ((card_part p g).trans_le (ht g))
  choose a d hd using h
  refine ⟨a, d, fun s => ?_⟩
  conv_lhs =>
    enter [2, x]
    rw [mono_sep p, ← Finset.prod_mul_distrib]
  rw [separate_sum p (fun g x => L g x * mono c b x s)]
  simp only [mono_exp, ← mul_assoc, hd]

theorem assemble {F U : Type} [Fintype F] [Fintype U] {m t : ℕ}
    (part : U → V → Fin m) (A : F → (V → Bool) → ℝ)
    (L : U → Fin m → (V → Bool) → ℝ)
    (h : ∀ x, (∏ f, A f x) = ∑ u, ∏ g, L u g (restrict (part u) g x))
    (ht : ∀ u g, 2^(vol (part u) g) ≤ t) (c b : V → ℝ) :
    ∃ a d, weighted V F A c b = SPS (Fintype.card U) m t a d := by
  choose a d hd using fun u => separate_weight (part u) (L u) c b (ht u)
  let e := Fintype.equivFin U
  refine ⟨fun i => a (e.symm i), fun i => d (e.symm i), ?_⟩
  funext s
  unfold weighted SPS
  change (∑ x, (∏ f, A f x) * mono c b x s) = _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv e
  intro u
  simpa using hd u s

end
end Thirteen.Contraction
