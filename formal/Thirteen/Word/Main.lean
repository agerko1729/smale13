module

public import Thirteen.Word.Algebra

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter Set
open scoped Topology

/-- A zero target makes no sign demand. -/
def SignTube (a : ℝ) : Set ℝ := {x | (0 < a → 0 < x) ∧ (a < 0 → x < 0)}

theorem tube_self (x : ℝ) : x ∈ SignTube x := ⟨id, id⟩

theorem tube_open (x : ℝ) : IsOpen (SignTube x) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have he : SignTube x = Iio 0 := by ext y; simp [SignTube, h, not_lt.mpr h.le]
    rw [he]; exact isOpen_Iio
  · have he : SignTube 0 = univ := by ext y; simp [SignTube]
    rw [he]; exact isOpen_univ
  · have he : SignTube x = Ioi 0 := by ext y; simp [SignTube, h, not_lt.mpr h.le]
    rw [he]; exact isOpen_Ioi

theorem tube_mul {a x c : ℝ} (hx : x ∈ SignTube a) (hc : 0 < c) :
    c*x ∈ SignTube a :=
  ⟨fun h => mul_pos hc (hx.1 h), fun h => mul_neg_of_pos_of_neg hc (hx.2 h)⟩

theorem tube_alternates {R : ℕ} {x y : Fin (R+1) → ℝ}
    (hx : Alternates x) (he : ∀ i, y i ∈ SignTube (x i)) : Alternates y := by
  intro i
  rcases mul_neg_iff.mp (hx i) with h | h
  · exact mul_neg_of_pos_of_neg ((he _).1 h.1) ((he _).2 h.2)
  · exact mul_neg_of_neg_of_pos ((he _).2 h.1) ((he _).1 h.2)

theorem Builds.realize {L n : ℕ} {f : ℝ → ℝ} (hf : Builds L f) (X : Fin n → ℝ) :
    ∃ w : List Stage, w.length ≤ L ∧ ∃ Y : Fin n → ℝ,
      (∀ i, Flights w (X i) (Y i)) ∧ ∀ i, Y i - X i ∈ SignTube (f (X i)) := by
  obtain ⟨u, v, k, hu, _, a, ha, he, hn⟩ := hf
  obtain ⟨D, _, hd, _, hg⟩ := hu.appU
  have hi (i : Fin n) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      X i ∈ D h ∧ u h (X i) - X i ∈ SignTube (f (X i)) := by
    have ht : Tendsto (fun h : ℝ => (h, X i)) (𝓝[>] 0) (𝓝 (0, X i)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have ht' : Tendsto (fun h : ℝ => a h (X i)) (𝓝[>] 0) (𝓝 (f (X i))) := by
      rw [← he]
      exact (ha.cont _).tendsto.comp ht
    filter_upwards [self_mem_nhdsWithin, ht.eventually (hd _), ht.eventually (hn _),
        ht'.eventually ((tube_open _).eventually_mem (tube_self _))] with h hp hh eh uh
    refine ⟨hh, ?_⟩
    rw [eh]
    exact tube_mul uh (pow_pos hp _)
  obtain ⟨h, hh⟩ := (eventually_all.mpr hi).exists
  let U := fun i => {z | z - X i ∈ SignTube (f (X i))}
  have hU (i) : U i ∈ 𝓝 (u h (X i)) :=
    (continuousAt_id.sub continuousAt_const) ((tube_open _).mem_nhds (hh i).2)
  obtain ⟨w, hw, Y, hY⟩ := hg h n X U (fun i => (hh i).1) hU
  exact ⟨w, hw, Y, fun i => (hY i).1, fun i => (hY i).2⟩

end Thirteen.Word

namespace Thirteen

/-- A bounded word of regular affine-rational flights retains all the sampled signs. -/
theorem realize_word {k m t R : ℕ} (_hk : 0 < k) (_hm : 0 < m) (ht : 0 < t)
    (c b : Fin k → Fin m → Fin t → ℝ) (X : Fin (R+1) → ℝ)
    (ha : Alternates (fun i => SPS k m t c b (X i))) :
    ∃ w : List Stage, w.length ≤ 3*k*t*8^m ∧ ∃ Y : Fin (R+1) → ℝ,
      (∀ i, Flights w (X i) (Y i)) ∧ Alternates (fun i => Y i-X i) := by
  obtain ⟨w, hw, Y, hy, he⟩ := (Word.sps_builds ht c b).realize X
  exact ⟨w, hw, Y, hy, Word.tube_alternates ha he⟩

#print axioms realize_word

end Thirteen
