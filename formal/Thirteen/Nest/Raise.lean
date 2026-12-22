module

public import Thirteen.Nest.Rational
public import Thirteen.Nest.Dilation

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

open Polynomial

/-- Raising the degree by a small positive leading coefficient and
shrinking both phase coordinates produces this monic primitive. -/
def raised (f : Polynomial ℝ) (w : ℝ) (D : ℕ) := C w * f.comp (C w⁻¹ * X) + X ^ D

theorem raised_eval (f : Polynomial ℝ) {D : ℕ} (hd : 0 < D) {w : ℝ} (hw : 0 < w) (u : ℝ) :
    (raised f w D).eval (w*u) = w * (tiltAt f D (w^(D-1))).eval u := by
  simp only [raised,tiltAt,eval_add,eval_mul,eval_comp,eval_X,eval_C,eval_pow]
  rw [inv_mul_cancel_left₀ hw.ne',mul_pow,show w^D = w*w^(D-1) by
    rw [← pow_succ',Nat.sub_add_cancel hd]]
  ring

theorem raised_data {f : Polynomial ℝ} {D : ℕ} (hc : f.natDegree < D)
    (hf : f.eval 0 = 0) {w : ℝ} (hw : 0 < w) :
    (raised f w D).Monic ∧ (raised f w D).natDegree = D ∧ (raised f w D).eval 0 = 0 := by
  have hlt : (C w * f.comp (C w⁻¹ * X)).natDegree < (X ^ D : Polynomial ℝ).natDegree := by
    rw [natDegree_C_mul hw.ne',natDegree_comp,natDegree_C_mul (inv_ne_zero hw.ne'),
      natDegree_X,mul_one,natDegree_X_pow]
    exact hc
  unfold raised
  refine ⟨(monic_X_pow D).add_of_right (degree_lt_degree hlt),?_,?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt hlt,natDegree_X_pow]
  · simp [hf,show D ≠ 0 by omega]

private theorem RegularSignals.weight {f : Polynomial ℝ} {D R : ℕ} {a b : ℝ}
    {x : Fin (R+1) → ℝ} (h : RegularSignals f a b x) (hd : 1 < D) :
    ∃ w : ℝ, 0 < w ∧ RegularSignals (tiltAt f D (w^(D-1))) a b x := by
  have hc : Tendsto (fun w : ℝ => w^(D-1)) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hg : Continuous (fun w : ℝ => w^(D-1)) := by fun_prop
    simpa [show D - 1 ≠ 0 by omega] using hg.tendsto (0 : ℝ)
  have hu : ∀ᶠ w in 𝓝[>] (0:ℝ), RegularSignals (tiltAt f D (w^(D-1))) a b x :=
    (hc.eventually (h.nearby D)).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < w from self_mem_nhdsWithin).and hu).exists

/-- One can monotonically increase the exact degree, including from odd to
even, while retaining the count and obtaining rational coefficients. -/
theorem paired_raise {F : Polynomial ℝ} {μ : ℝ} {d R D : ℕ} (hd : F.natDegree = d)
    (hl : 0 < F.leadingCoeff) (hn : 1 < d) (ho : Odd d) (hμ : 0 < μ)
    (hp : Paired F μ R) (hle : d ≤ D) : ManyRational D R := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact paired_rational hd hl hn ho hμ hp
  obtain ⟨w,hw,hm,he⟩ := normalize hd hl hn ho hμ
  obtain ⟨a,b,x,h⟩ := paired_signals hμ hw hp
  have hf := normalized_zero F μ w
  obtain ⟨p,_,hr⟩ := h.choose_regular (return_slopes hf)
  obtain ⟨_,he',hf'⟩ := shifted_data hm he hf hn p
  let g := shifted (normalized F μ w) p
  have hD : 1 < D := hn.trans hlt
  obtain ⟨v,hv,hv'⟩ := hr.weight hD
  obtain ⟨hm',hd',hg⟩ := raised_data (he'.trans_lt hlt) hf' hv
  have hs := hv'.toSignals.dilate hv (raised_eval g (by omega : 0 < D) hv)
  obtain ⟨q,_,hq⟩ := hs.choose_regular (return_slopes hg)
  obtain ⟨hm'',hd'',hg'⟩ := shifted_data hm' hd' hg hD q
  exact hq.rational hm'' hd'' hg'

#print axioms paired_raise

end Thirteen.Classic
