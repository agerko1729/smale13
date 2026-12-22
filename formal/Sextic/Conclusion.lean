module

public import Sextic.Asymptotics
public import Sextic.Bands
public import Sextic.DegreeClearing
public import Sextic.PhaseEnergy

@[expose] public section

/-!
# The approximation proposition and its consequences

The field, section coordinate and normalized displacement below have the
meanings in the proof. ReturnApproximation is a proposition about small
errors on finite-time arcs. This file does not postulate it as an axiom.
The Hilbert-number theorems visibly take it as a hypothesis.
-/

noncomputable section
open Hilbert16 Set Filter Topology
open scoped ENNReal
namespace Sextic

def orderAt (b : ℕ) := b^4+1

theorem orderAt_valid {b : ℕ} (hb : 2 ≤ b) : 3 ≤ orderAt b := by
  have h2 : 2^4 ≤ b^4 := Nat.pow_le_pow_left hb 4
  unfold orderAt
  omega

/-- Finite-time estimates for the actual, sheared-back polynomial field.
No periodic orbit or fixed point is included among the data. -/
structure Approximation (b : ℕ) (η : ℝ) where
  data : Degree.Data
  bounded : data.bounded (b^2)
  regular : data.regular
  order : data.K = (orderAt b : ℝ)
  eps_pos : 0 < data.ε
  R_large : (b^2 : ℕ) < data.R
  κ : ℝ
  κ_pos : 0 < κ
  e : Fin (b^2-1) → ℝ
  e_small : ∀ i, 0 < e i ∧ e i < 1/4
  factor : Fin (b^2-1) → ℝ
  factor_ne : ∀ i, factor i ≠ 0
  ret : ℝ → ℝ
  positive : ∀ i θ, θ ∈ window (orderAt b) →
    0 < deriv ret (phaseOrdinate data.R e i θ)
  travel : ∀ i θ, θ ∈ window (orderAt b) →
    ∀ᶠ r in 𝓝 (phaseOrdinate data.R e i θ), ∃ T z,
      Hit (Degree.approxField data b κ) (-2 * data.R) r (ret r) T z
  error : ∀ i, C1CloseOn (window (orderAt b)) (phaseProfile (orderAt b))
      (displacement ret (phaseOrdinate data.R e i) (factor i)) η

/-- The simultaneous small-error property used in the counting argument. -/
def ReturnApproximation : Prop :=
  ∀ b : ℕ, 2 ≤ b → Even b → ∀ η : ℝ, 0 < η → Nonempty (Approximation b η)

def Approximation.toBands {b : ℕ} {η : ℝ} (H : Approximation b η) (hb : 2 ≤ b) :
    ReturnBands (Degree.approxField H.data b H.κ) (b^2) (orderAt b) where
  cut := -2 * H.data.R
  P := H.ret
  y := phaseOrdinate H.data.R H.e
  c := H.factor
  nonzero := H.factor_ne
  charts i θ _ := (phaseOrdinate_contDiffAt (H.e_small i) H.R_large θ).differentiableAt
    (by simp)
  separate _ _ _ _ hθ hφ he :=
    phaseOrdinate_inj (orderAt_valid hb) H.e_small H.R_large hθ hφ he
  multiplier := H.positive
  arcs := H.travel

theorem field_of_approximation {b : ℕ} (hb : 2 ≤ b)
    (h : ∀ η : ℝ, 0 < η → Nonempty (Approximation b η)) :
    ∃ V : Field, DegreeLE V (29*b-1) ∧ (count b : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨η,hη,hcount⟩ := count_from_bands (orderAt_valid hb)
  obtain ⟨H⟩ := h η hη
  refine ⟨Degree.physicalField H.data b H.κ,
    Degree.physicalField_degree hb H.data H.bounded H.κ, ?_⟩
  rw [Degree.limitCycles_encard_eq H.data b H.κ_pos.ne']
  have hd := hcount _ _ (H.toBands hb) H.error
  simpa only [orderAt, Nat.add_sub_cancel, count] using hd

theorem one_field_of_approximation (h : ReturnApproximation) {n : ℕ} (hn : 58 ≤ n) :
    ∃ V : Field, DegreeLE V n ∧ (countAt n : ℕ∞) ≤ (limitCycles V).encard := by
  obtain ⟨hb,hbe⟩ := size_valid n hn
  obtain ⟨V,hd,hc⟩ := field_of_approximation hb (h _ hb hbe)
  exact ⟨V, fun i => (hd i).trans ((Nat.sub_le _ _).trans (size_bounds n).1), hc⟩

theorem hilbert_of_approximation (h : ReturnApproximation) {n : ℕ} (hn : 58 ≤ n) :
    (countAt n : ℕ∞) ≤ hilbertNumber n := by
  obtain ⟨V, hd, hc⟩ := one_field_of_approximation h hn
  exact hc.trans (field_le_hilbert hd)

def SexticLowerBound : Prop :=
  ENNReal.ofReal (1 / (29 : ℝ)^6) ≤ liminf hilbertRatio atTop

theorem sextic_of_approximation (h : ReturnApproximation) : SexticLowerBound :=
  liminf_of_count_le ((eventually_ge_atTop 58).mono fun _ hn => hilbert_of_approximation h hn)

theorem exceeds_quartic_of_approximation (h : ReturnApproximation) :
    ∀ᶠ n : ℕ in atTop, (↑(n^4 : ℕ) : ℕ∞) < hilbertNumber n := by
  filter_upwards [count_exceeds_quartic, eventually_ge_atTop 58] with n hc hn
  exact lt_of_lt_of_le (by exact_mod_cast hc) (hilbert_of_approximation h hn)

end Sextic
