module

public import Sextic.Transition
public import Sextic.DegreeLeg
public import Sextic.PassageOuter

@[expose] public section

/-! Energy charts for the sections, and local arcs of the rational field. -/
noncomputable section
open Filter Set Topology Hilbert16
namespace Sextic

def bottom (m : ℕ) (R s : ℝ) := point (ordinate m R s)

def Journey (A : Degree.Data) (s f : ℝ) (X Y : ℝ → Plane) : Prop :=
  ∃ M : Transition, M.Jet s f ∧ ∀ᶠ p in 𝓝 (Transition.base s),
    0 < p.1.1 → Degree.Leg (Passage.perturbed A p.1.1 p.1.2) (-2*A.R) (X p.2) (Y (M p))

/-- A local first-hit map with a prescribed zero-width first variation.
The map ret at strictly positive widths is common to every patch. -/
def LocalReturn (A : Degree.Data) (ret : Transition) (r f : ℝ) : Prop :=
  ∃ M : Transition, M.Jet r f ∧ ∀ᶠ p in 𝓝 (Transition.base r), 0 < p.1.1 →
    ret p = M p ∧ ∃ T z, Degree.RationalHit (Passage.perturbed A p.1.1 p.1.2)
      (-2*A.R) p.2 (ret p) T z


def Move (A : Degree.Data) (s f : ℝ) (X Y : ℝ × ℝ → Plane) : Prop :=
  ∃ M : Transition, M.Jet s f ∧ ∀ᶠ p in 𝓝 (Transition.base s), 0 < p.1.1 →
    Degree.Leg (Passage.perturbed A p.1.1 p.1.2) (-2*A.R) (X (p.1.1,p.2)) (Y (p.1.1,M p))

lemma Degree.Away.eventually {cut : ℝ} {x : Plane} (h : Degree.Away cut x) :
    ∀ᶠ y in 𝓝 x, Degree.Away cut y := by
  rcases h with h|h
  · exact ((continuous_apply 0).continuousAt.eventually_ne h).mono fun _ ht => Or.inl ht
  exact ((continuous_apply 1).continuousAt.tendsto.eventually (lt_mem_nhds h)).mono fun _ ht => Or.inr ht

lemma Move.join {A : Degree.Data} {s f g : ℝ} {X Y Z : ℝ × ℝ → Plane}
    (h : Move A s f X Y) (k : Move A s g Y Z)
    (hY : ContinuousAt Y (0,s)) (hy : Degree.Away (-2*A.R) (Y (0,s))) :
    Move A s (f+g) X Z := by
  obtain ⟨F,hf,h₁⟩ := h
  obtain ⟨G,hg,h₂⟩ := k
  refine ⟨G.comp F,hf.comp hg,?_⟩
  have hF := hf.1.1.self_of_nhds.1
  have ht : Tendsto (Transition.advance F) (𝓝 (Transition.base s)) (𝓝 (Transition.base s)) := by
    have he := (continuousAt_fst.prodMk hF).tendsto
    rw [hf.value] at he
    exact he
  have ht' : Tendsto (fun q : Params => (q.1.1,F q)) (𝓝 (Transition.base s)) (𝓝 (0,s)) := by
    have he := (continuousAt_fst.fst.prodMk hF).tendsto
    rw [hf.value] at he
    exact he
  filter_upwards [h₁,ht.eventually h₂, (hY.tendsto.comp ht').eventually hy.eventually] with p h k hy hp
  exact (h hp).join (k hp) hy

lemma Journey.join {A : Degree.Data} {s f g : ℝ} {X Y Z : ℝ → Plane}
    (h : Journey A s f X Y) (k : Journey A s g Y Z)
    (hY : ContinuousAt Y s) (hy : Degree.Away (-2*A.R) (Y s)) :
    Journey A s (f+g) X Z :=
  Move.join (X:=fun p => X p.2) (Y:=fun p => Y p.2) (Z:=fun p => Z p.2)
    h k (hY.comp_of_eq continuousAt_snd rfl) hy
end Sextic
