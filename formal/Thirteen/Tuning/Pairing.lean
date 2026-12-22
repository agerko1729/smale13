module

public import Thirteen.Tuning.Calibration
public import Thirteen.Tuning.Mate

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

theorem Family.excursion (f : Family) {F : Polynomial ℝ} {σ b s : ℝ} {m : ℕ} {q : Param}
    (hh : 0 < q.1) (hb : 0 < b) (hs : 0 ≤ s)
    (hp : ∀ t, 0 ≤ t → profile F σ t = f.p q t) :
    Excursion F (mass m q.1) σ (f.hi m b q s 0) (f.lo m b q s 0) := by
  have ht := peak_pos (m := m) hh hb hs
  have hU := f.up hh ht
  have hL := f.low hh ht
  refine ⟨peak m b q s,ht,_,_,?_,?_,rfl,rfl⟩
  · refine ⟨hU.cont,by rw [hp _ ht.le,hU.peak],?_,?_⟩
    · intro t h
      rw [hp _ h.1]
      exact hU.above t h
    · intro t h
      rw [hp _ h.1.le]
      exact hU.deriv t h
  · refine ⟨hL.cont,by rw [hp _ ht.le,hL.peak],?_,?_⟩
    · intro t h
      rw [hp _ h.1]
      exact hL.below t h
    · intro t h
      rw [hp _ h.1.le]
      exact hL.deriv t h

namespace Factory
variable {D m R : ℕ} {u v : List Letter} (F : Factory D m u v)
  {a z : ℝ} {X A B : Fin (R+1) → ℝ}

def right (q : Param) (s : ℝ) := F.plus.hi m F.b q s 0
def left (a z : ℝ) (q : Param) (s : ℝ) :=
  F.minus.hi m F.b q (Mate F.plus F.minus m F.b a z q s) 0

theorem pair_at (ha : 0 < a) {q : Param} (h : Matched F.plus F.minus m F.b a z q)
    (hx : StrictMono X) (hin : ∀ i, X i ∈ Icc a z)
    (hs : Alternates (fun i => F.right q (X i)-F.left a z q (X i))) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree = D ∧ 0 < G.leadingCoeff ∧ Paired G μ R := by
  obtain ⟨G,hg,hg',he⟩ := F.polynomials q h.pos
  refine ⟨G, mass m q.1, mass_pos m h.pos, hg,hg', a,z,F.right q,F.left a z q,X,?_,?_,?_,?_,hx,hin,hs⟩
  · exact (F.plus.high_cont_label h.pos F.b_pos).mono (fun _ ht => ha.le.trans ht.1)
  · exact (F.plus.high_mono h.pos F.b_pos).mono (fun _ ht => ha.le.trans ht.1)
  · intro x hx' y hy' hxy
    exact F.minus.high_mono h.pos F.b_pos (ha.le.trans (h.mate F.b_pos ha.le hx').1.1)
      (ha.le.trans (h.mate F.b_pos ha.le hy').1.1) (h.mono F.b_pos ha.le hx' hy' hxy)
  · intro s hs'
    obtain ⟨ht,he'⟩ := h.mate F.b_pos ha.le hs'
    refine ⟨F.plus.lo m F.b q s 0,
      F.plus.excursion h.pos F.b_pos (ha.le.trans hs'.1) (fun t ht => (he t ht).1),?_⟩
    rw [←he']
    exact F.minus.excursion h.pos F.b_pos (ha.le.trans ht.1) (fun t ht => (he t ht).2)

theorem pair (F : Factory D m u v) (hx : StrictMono X) (hp : 0 < X 0)
    (hu : ∀ i, Passes u (X i) (A i)) (hv : ∀ i, Passes v (X i) (B i))
    (hs : Alternates (fun i => A i-B i)) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree = D ∧ 0 < G.leadingCoeff ∧ Paired G μ R := by
  let a := X 0/2
  let z := X (Fin.last R)+1
  have ha : 0 < a := half_pos hp
  have hin (i : Fin (R+1)) : X i ∈ Ioo a z :=
    ⟨(half_lt_self hp).trans_le (hx.monotone (Fin.zero_le i)),
      lt_of_le_of_lt (hx.monotone (Fin.le_last i)) (lt_add_one _)⟩
  obtain ⟨q,hq,heq⟩ := F.calibration ha ((hin 0).1.trans (hin 0).2)
  have hm (n : ℕ) : Matched F.plus F.minus m F.b a z (q n) :=
    ⟨(heq n).1,(heq n).2.1,(heq n).2.2⟩
  let H := fun n i => F.right (q n) (X i)-F.left a z (q n) (X i)
  have hlim (i : Fin (R+1)) :
      Tendsto (fun n => H n i / rho m (q n).1) atTop (𝓝 (A i-B i)) := by
    have hip := ha.trans (hin i).1
    have h₁ := F.realizes₁ q (fun _ => X i) _ _ hq tendsto_const_nhds hip (hu i)
    have hM := hq.mate (F.shape₁ _ F.zero_square) (F.shape₂ _ F.zero_square) hm ha.le (hin i)
    have h₂ := F.realizes₂ q _ _ _ hq hM hip (hv i)
    simpa only [H,right,left,sub_div] using h₁.sub h₂
  have h : ∀ᶠ n in atTop, Alternates (H n) := by
    apply eventually_all.mpr
    intro i
    have h' := ((hlim i.castSucc).mul (hlim i.succ)).eventually_lt_const (hs i)
    filter_upwards [h'] with n hn
    have hr := rho_pos m (hm n).pos
    rw [div_mul_div_comm,div_lt_iff₀ (mul_pos hr hr),zero_mul] at hn
    exact hn
  obtain ⟨n,hn⟩ := h.exists
  exact F.pair_at ha (hm n) hx (fun i => ⟨(hin i).1.le,(hin i).2.le⟩) hn

end Factory
end Thirteen.Classic.Tuning
