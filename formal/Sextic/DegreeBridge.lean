module

public import Sextic.Conclusion

@[expose] public section

/-! Finite-time assumptions before clearing denominators and shearing. -/

noncomputable section

open Set Filter Topology Hilbert16
namespace Sextic

namespace Degree

/-- The open traversal avoids the closed ray. This extra endpoint clearance
ensures stability of the first-hit property under small perturbations. -/
structure RationalHit (a : Data) (cut r s T : ℝ) (z : ℝ → Plane) : Prop where
  incoming : r < cut
  outgoing : s < cut
  transverse : rational a (point r) 0 ≠ 0
  positive : 0 < T
  start : z 0 = point r
  finish : z T = point s
  ode : ∀ t ∈ Icc 0 T, HasDerivAt z (rational a (z t)) t
  finalTransverse : rational a (point s) 0 ≠ 0
  clearance : ∀ t ∈ Ioo 0 T, z t 0 ≠ 0 ∨ cut < z t 1

end Degree

structure RationalApproximation (b : ℕ) (η : ℝ) where
  data : Degree.Data
  bounded : data.bounded (b^2)
  regular : data.regular
  order : data.K = (orderAt b : ℝ)
  eps_pos : 0 < data.ε
  R_large : (b^2 : ℕ) < data.R
  e : Fin (b^2-1) → ℝ
  e_small : ∀ i, 0 < e i ∧ e i < 1/4
  factor : Fin (b^2-1) → ℝ
  factor_ne : ∀ i, factor i ≠ 0
  ret : ℝ → ℝ
  positive : ∀ i θ, θ ∈ window (orderAt b) →
    0 < deriv ret (phaseOrdinate data.R e i θ)
  travel : ∀ i θ, θ ∈ window (orderAt b) →
    ∀ᶠ r in 𝓝 (phaseOrdinate data.R e i θ), ∃ T z,
      Degree.RationalHit data (-2 * data.R) r (ret r) T z
  error : ∀ i, C1CloseOn (window (orderAt b)) (phaseProfile (orderAt b))
      (displacement ret (phaseOrdinate data.R e i) (factor i)) η

end Sextic
