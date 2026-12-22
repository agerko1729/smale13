module

public import Thirteen.Tuning.Main

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology
open scoped NNReal

/-- Smoothness of the right profile as a function of squared distance
forces the linear coefficient of the primitive to vanish. -/
theorem profile_flat {F : Polynomial ℝ} {P : ℝ → ℝ} (hp : DifferentiableAt ℝ P 0)
    (he : ∀ t, 0 ≤ t → profile F 1 t = P t) : F.coeff 1 = 0 := by
  have hq : HasDerivAt (fun u : ℝ => u^2 / 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0:ℝ)).div_const 2)
  have hd : HasDerivAt (fun u : ℝ => P (u^2/2)) 0 0 := by
    have hp' : HasDerivAt P (deriv P 0) ((0:ℝ)^2/2) := by simpa using hp.hasDerivAt
    simpa only [Function.comp_def,mul_zero] using hp'.comp 0 hq
  have eqn (u : ℝ) (hu : u ∈ Ici 0) : F.eval u = P (u^2/2) := by
    rw [← he _ (by positivity),profile,one_mul,show 2*(u^2/2) = u^2 by ring,Real.sqrt_sq hu]
  have hs : HasDerivWithinAt (fun u => F.eval u) 0 (Ici 0) 0 :=
    hd.hasDerivWithinAt.congr_of_mem eqn (show (0:ℝ) ∈ Ici 0 by simp)
  have ht := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) (F.hasDerivAt 0).hasDerivWithinAt hs
  simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] using ht

namespace Tuning
namespace Factory
variable {D m R : ℕ} {u v : List Letter} (F : Factory D m u v)
  {a z : ℝ} {X A B : Fin (R+1) → ℝ}

theorem pair_flat_at (ha : 0 < a) {q : Param} (h : Matched F.plus F.minus m F.b a z q)
    (hx : StrictMono X) (hin : ∀ i, X i ∈ Icc a z)
    (hs : Alternates (fun i => F.right q (X i)-F.left a z q (X i))) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree = D ∧ 0 < G.leadingCoeff ∧ G.coeff 1 = 0 ∧ Paired G μ R := by
  obtain ⟨G,hg,hg',he⟩ := F.polynomials q h.pos
  refine ⟨G, mass m q.1, mass_pos m h.pos, hg,hg',?_,a,z,F.right q,F.left a z q,X,?_,?_,?_,?_,hx,hin,hs⟩
  · exact profile_flat ((F.plus.pc q).differentiable (by simp) 0) (fun t ht => (he t ht).1)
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

theorem pair_flat (F : Factory D m u v) (hx : StrictMono X) (hp : 0 < X 0)
    (hu : ∀ i, Passes u (X i) (A i)) (hv : ∀ i, Passes v (X i) (B i))
    (hs : Alternates (fun i => A i-B i)) :
    ∃ G : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ G.natDegree = D ∧ 0 < G.leadingCoeff ∧ G.coeff 1 = 0 ∧ Paired G μ R := by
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
  exact F.pair_flat_at ha (hm n) hx (fun i => ⟨(hin i).1.le,(hin i).2.le⟩) hn

end Factory

end Tuning

/-- Finite sign changes between two positive scalar words can be closed
along paired excursions of one Liénard polynomial. -/
theorem realize_flat_words {D m J R : ℕ} (hD : Odd D) (hd : 100*(m+3)*(J+1) ≤ D)
    (w₁ w₂ : List Letter) (h₁ : w₁.length ≤ J) (h₂ : w₂.length ≤ J)
    (dg₁ : ∀ g ∈ w₁, g.Q.natDegree ≤ m) (dg₂ : ∀ g ∈ w₂, g.Q.natDegree ≤ m)
    (X A B : Fin (R+1) → ℝ) (hx : StrictMono X) (hp : 0 < X 0)
    (ha : ∀ i, Passes w₁ (X i) (A i)) (hb : ∀ i, Passes w₂ (X i) (B i))
    (hs : Alternates (fun i => A i - B i)) :
    ∃ F : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ F.natDegree = D ∧ 0 < F.leadingCoeff ∧ F.coeff 1 = 0 ∧ Paired F μ R := by
  obtain ⟨H⟩ := Tuning.make_factory hD hd w₁ w₂ h₁ h₂ dg₁ dg₂
  exact H.pair_flat hx hp ha hb hs

#print axioms realize_flat_words


end Thirteen.Classic
