module

public import Thirteen.Word.Symbolic

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter Set
open scoped Topology

theorem flights_append {w v : List Stage} {x y z : ℝ}
    (h : Flights w x y) (k : Flights v y z) : Flights (w ++ v) x z := by
  induction w generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact k
  | cons g w ih =>
    obtain ⟨t, ht, hu⟩ := h
    exact ⟨t, ht, ih hu⟩

def translate (a : ℝ) : Stage := ⟨0, a, 0, 1⟩

theorem translate_flight (a x : ℝ) : (translate a).Flight x (x + a) := by
  refine ⟨fun t => x + t * a, by simp, by simp, fun t _ => ⟨by simp [translate, Stage.den], ?_⟩⟩
  simpa [translate, Stage.vel, Stage.num, Stage.den] using
    ((hasDerivAt_id t).mul_const a).const_add x

/-- Arbitrarily accurate simultaneous realizations on a finite set of labels. -/
def Approx (L : ℕ) (f : Family) : Prop :=
  ∃ D : ℝ → Set ℝ, (∀ h, IsOpen (D h)) ∧ Near (fun h x => x ∈ D h) ∧
    (∀ h x, x ∈ D h → ContinuousAt (f h) x) ∧
    ∀ (h : ℝ) (n : ℕ) (X : Fin n → ℝ) (U : Fin n → Set ℝ),
      (∀ i, X i ∈ D h) → (∀ i, U i ∈ 𝓝 (f h (X i))) →
      ∃ w : List Stage, w.length ≤ L ∧ ∃ Y : Fin n → ℝ,
        ∀ i, Flights w (X i) (Y i) ∧ Y i ∈ U i

variable {f g : Family} {L M : ℕ}

theorem Approx.mono (hf : Approx L f) (hle : L ≤ M) : Approx M f := by
  obtain ⟨D, ho, hn, hc, hr⟩ := hf
  refine ⟨D, ho, hn, hc, ?_⟩
  intro h n X U hx hu
  obtain ⟨w, hw, Y, hy⟩ := hr h n X U hx hu
  exact ⟨w, hw.trans hle, Y, hy⟩

theorem Approx.changeTime (hf : Approx L f) {θ : ℝ → ℝ}
    (ht : Sym (fun h _ => θ h)) (h0 : θ 0 = 0) : Approx L (fun h x => f (θ h) x) := by
  obtain ⟨D, ho, hn, hc, hr⟩ := hf
  exact ⟨fun h => D (θ h), fun h => ho (θ h), hn.subst ht Sym.label (fun _ => h0),
    fun h => hc (θ h), fun h => hr (θ h)⟩

theorem Approx.then (hf : Approx L f) (hg : Approx M g) (hs : Sym f) :
    Approx (L+M) (fun h x => g h (f h x)) := by
  obtain ⟨D, od, nd, cd, fd⟩ := hf
  obtain ⟨E, oe, ne, ce, fe⟩ := hg
  refine ⟨fun h => {x | x ∈ D h ∧ f h x ∈ E h}, ?_, ?_, ?_, ?_⟩
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hy⟩
    exact inter_mem ((od h).mem_nhds hx) ((cd h x hx) ((oe h).mem_nhds hy))
  · intro x
    exact (nd x).and (ne.comp hs x)
  · intro h x hx
    exact (ce h (f h x) hx.2).comp (cd h x hx.1)
  · intro h n X U hx hu
    let V : Fin n → Set ℝ := fun i => E h ∩ (g h) ⁻¹' interior (U i)
    have hv (i : Fin n) : V i ∈ 𝓝 (f h (X i)) :=
      inter_mem ((oe h).mem_nhds (hx i).2)
        ((ce h _ (hx i).2) (interior_mem_nhds.mpr (hu i)))
    obtain ⟨w, hw, Y, hy⟩ := fd h n X V (fun i => (hx i).1) hv
    obtain ⟨v, hv', Z, hz⟩ := fe h n Y U (fun i => (hy i).2.1)
      (fun i => mem_interior_iff_mem_nhds.mp (hy i).2.2)
    refine ⟨w ++ v, by simpa using Nat.add_le_add hw hv', Z, ?_⟩
    exact fun i => ⟨flights_append (hy i).1 (hz i).1, (hz i).2⟩

theorem approx_id : Approx 0 (fun _ x => x) := by
  refine ⟨fun _ => univ, fun _ => isOpen_univ, Near.of_all (by simp),
    fun _ _ _ => continuousAt_id, ?_⟩
  intro h n X U _ hu
  exact ⟨[], le_rfl, X, fun i => ⟨rfl, mem_of_mem_nhds (hu i)⟩⟩

theorem approx_translation (a : ℝ → ℝ) : Approx 1 (fun h x => x + a h) := by
  refine ⟨fun _ => univ, fun _ => isOpen_univ, Near.of_all (by simp),
    fun _ _ _ => continuousAt_id.add continuousAt_const, ?_⟩
  intro h n X U _ hu
  exact ⟨[translate (a h)], le_rfl, fun i => X i + a h,
    fun i => ⟨⟨_, translate_flight _ _, rfl⟩, mem_of_mem_nhds (hu i)⟩⟩

end Thirteen.Word
