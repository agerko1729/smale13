module

public import Thirteen.Basic
public import Thirteen.Statement
public import Thirteen.Plane.Main

@[expose] public section

noncomputable section
namespace Thirteen
open Set Filter Topology Hilbert16 Sextic Sextic.Degree

/-- Unfold the geometric statement into one about global solution curves.
Follows the public statement in agerko1729/hilbert-16-sextic. -/
theorem manyOrbits {d N : ℕ} {V : Hilbert16.Field} (hd : ∀ i, (V i).totalDegree = d)
    (hN : (N : ℕ∞) ≤ (limitCycles V).encard) : ManyOrbits d N := by
  obtain ⟨S, hS, hi⟩ := (le_encard_iff_exists_fin_injective _ _).mp hN
  have hex : ∀ i, PeriodicOrbit V (S i) := fun i => (hS i).1
  unfold PeriodicOrbit at hex
  choose γ hγ hne hT hC using hex
  refine ⟨V,hd,γ,?_,?_⟩
  · intro i j h
    exact hi ((hC i).symm.trans (h.trans (hC j)))
  intro i
  obtain ⟨U,hopen,hsub,hiso⟩ := (hS i).2
  refine ⟨hγ i,hne i,hT i,U,hopen,(hC i).symm ▸ hsub,?_⟩
  intro z hz hnon hper hinside
  exact (hiso _ ⟨z,hz,hnon,hper,rfl⟩ hinside).trans (hC i).symm

theorem negative_answer : NegativeAnswer := by
  intro C q
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨p,hp⟩ := exists_nat_gt q
  obtain ⟨d₀,hs⟩ := superpolynomial c p
  refine ⟨d₀+1,by omega,?_⟩
  intro d hd
  obtain ⟨V,hV,hN⟩ := hs d (by omega)
  refine ⟨c*d^p+1,?_,manyOrbits hV hN⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have he : (d : ℝ)^q ≤ (d : ℝ)^p := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hd' hp.le
  have hb := mul_le_mul hc.le he (by positivity) (by positivity)
  push_cast
  linarith

#print axioms negative_answer
end Thirteen
