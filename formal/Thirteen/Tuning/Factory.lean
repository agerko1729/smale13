module

public import Thirteen.Tuning.Paths

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology

def Family.action (f : Family) (b : ℝ) (y : Knobs) :=
  ∫ t in (1:ℝ)..b, (f.v (0,y) t)^2

def Knobs.square (δ : ℝ) := (Icc (-δ) δ).prod (Icc (-δ) δ)

/-- Approximation only at inlets where a word has specified passages. -/
def Realizes (f : Family) (m : ℕ) (b : ℝ) (w : List Letter) : Prop :=
  ∀ (q : ℕ → Param) (s : ℕ → ℝ) (x z : ℝ),
    Path atTop q (0,0) → Tendsto s atTop (𝓝 x) → 0 < x → Passes w x z →
    Tendsto (fun i => f.hi m b (q i) (s i) 0 / rho m (q i).1) atTop (𝓝 z)

/-- A family of normalized Liénard polynomials with two tilts. -/
structure Factory (D m : ℕ) (w₁ w₂ : List Letter) where
  plus : Family
  minus : Family
  b : ℝ
  δ : ℝ
  δpos : 0 < δ
  shape₁ : ∀ y ∈ Knobs.square δ, Shape plus y b
  shape₂ : ∀ y ∈ Knobs.square δ, Shape minus y b
  bottom : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Knobs.square δ, plus.p (0,y) 1 - minus.p (0,y) 1 = c*y.1
  tilt : ∀ h : ℝ, 0 < h → ∀ y z : ℝ, y < z → ∀ r : ℝ, ∀ t ∈ Icc 0 (b+δ),
    plus.p (h,(y,r)) t ≤ plus.p (h,(z,r)) t ∧ minus.p (h,(z,r)) t ≤ minus.p (h,(y,r)) t
  tilt' : ∀ h : ℝ, 0 < h → ∀ y z : ℝ, y < z → ∀ r : ℝ, ∀ t ∈ Ioc b (b+δ),
    plus.p (h,(y,r)) t < plus.p (h,(z,r)) t
  cross : ∃ c : ℝ, c ≠ 0 ∧ ∀ r ∈ Icc (-δ) δ,
    plus.action b (0,r) - minus.action b (0,r) = c*r
  polynomials : ∀ q : Param, 0 < q.1 → ∃ F : Polynomial ℝ,
    F.natDegree = D ∧ 0 < F.leadingCoeff ∧
    ∀ t, 0 ≤ t → profile F 1 t = plus.p q t ∧ profile F (-1) t = minus.p q t
  realizes₁ : Realizes plus m b w₁
  realizes₂ : Realizes minus m b w₂

end Thirteen.Classic.Tuning
