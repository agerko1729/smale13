module

public import Thirteen.Factory.Local
public import Thirteen.Factory.Tail
public import Thirteen.Factory.Assemble
public import Thirteen.Factory.Walk
public import Thirteen.Factory.Transfer

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {D m n : ℕ}

theorem realize (K : Board m n) (hD : 6 ≤ D) (s : Bool) (w : List Letter)
    (hw : w.length ≤ n) (he : ∀ i : Fin (n+1), K.entry (s,i) = w[i.val]?) :
    Realizes (family K D hD s) m (summit m n) w := by
  let f := family K D hD s
  let B := summit m n
  have hb := summit_bounds m n
  have hb' : 1/8 < B := by linarith [hb.1]
  have hf : ∀ y, f.p (0,y) = bare m n (sign s) y := formula_zero K D s
  intro q l x z hq hlim hx hp
  have hl : ∀ᶠ i in atTop, 0 < l i := hlim.eventually (lt_mem_nhds hx)
  let P := fun j y => Tendsto (fun i => f.hi m B (q i) (l i) (gate n j) / rho m (q i).1) atTop (𝓝 y)
  have h0 : P 0 x := by
    unfold P
    rw [gate_zero]
    apply peak_transfer (by norm_num) hb' (by linarith [hb.2])
      (formula_summit K D s) (summit_v hf 0) _ hq hx hlim
    intro t ht
    rw [zero_bare hf]
    exact below m n ht
  have h : P (n+1) z := by
    apply walk (Nat.le_succ_of_le hw) hx hp h0
    · intro j hj g hg u v hu huv hi
      let i : Fin (n+1) := ⟨j,hj⟩
      have hgi := (he i).trans hg
      exact active_transfer (cell_bounds i).1 (center_inner i) ((cell_bounds i).2.trans_lt hb')
        hq hl hu huv hi (core K hD (s,i) g hgi hq) (tail_active K hD (s,i) g hgi hq)
    · intro j hj hg u hu hi
      let i : Fin (n+1) := ⟨j,hj⟩
      have hgi := (he i).trans hg
      exact inactive_transfer (cell_bounds i).1 ((center_inner i).1.trans (center_inner i).2)
        ((cell_bounds i).2.trans_lt hb') hq hl hu hi (tail_inactive K hD (s,i) hgi hq)
  simpa only [P,gate_end] using h

end Wells

/-- A family encoding two positive words, with the two independent
coefficients required to align their lower excursions. -/
theorem make_factory {D m J : ℕ} (hD : Odd D) (hd : 100*(m+3)*(J+1) ≤ D)
    (w₁ w₂ : List Letter) (h₁ : w₁.length ≤ J) (h₂ : w₂.length ≤ J)
    (dg₁ : ∀ g ∈ w₁, g.Q.natDegree ≤ m) (dg₂ : ∀ g ∈ w₂, g.Q.natDegree ≤ m) :
    Nonempty (Factory D m w₁ w₂) := by
  let K := Wells.layout J w₁ w₂ dg₁ dg₂
  have hl : 6 ≤ D := by nlinarith
  exact Wells.produce K hD hd hl
    (Wells.realize K hl true w₁ h₁ (fun _ => rfl))
    (Wells.realize K hl false w₂ h₂ (fun _ => rfl))

#print axioms make_factory

end Thirteen.Classic.Tuning
