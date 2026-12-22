module

public import Thirteen.Gaussian.Contract
public import Thirteen.Gaussian.Identity
public import Thirteen.Gaussian.Signs
public import Thirteen.Alphabet.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Alphabet (pack budget K Q D R P m)
open Sums (bits radix graph_scale)
open Contraction (threshold)
open Graph (place)

theorem size_bound {x h : ℕ} (hx : 10 ≤ x) (hk : K x ≤ h) :
    SparseProducts (bits h) x := by
  have hx' : 0 < x := by omega
  have hh : x ≤ h := by
    have hQ := (Alphabet.params_pos hx').2.2.2.2.1
    exact ((by omega : x ≤ 100*x).trans (Nat.le_mul_of_pos_right _ hQ)).trans hk
  let r := radix h
  have he : h+1 < r := Nat.lt_two_pow_self
  have hr : 2 ≤ r := by omega
  have hm : r*r = 2^((2*h+1)+1) := by
    unfold r radix
    rw [← pow_add]
    congr 1
    omega
  have hn : (r*r)*((r*r)/2) = bits h := by
    unfold r radix bits
    rw [pow_succ]
    have ha : (2^h * 2) * (2^h * 2) = ((2^h)^2 * 2) * 2 := by ring
    rw [ha, Nat.mul_div_cancel _ (by decide)]
    have hp : 16^h = (2^h)^4 := by
      change (2^4)^h = (2^h)^4
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hp]
    ring
  obtain ⟨hnN,_,_,_⟩ := graph_scale 0 h (by omega)
  obtain ⟨hrN,hgN,hN⟩ := Alphabet.budget_range hx' hh
  obtain ⟨_,hβ,hγ⟩ := Alphabet.range hx hk (hnN.trans hgN) hN
  have hpow : 2^(K x) ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : threshold 1 (Q x) (m x) ≤ r := (Alphabet.layout_size hx).1.trans hpow
  obtain ⟨k,t,hk',ht,hsize,z,hz,Y,hY,heq⟩ :=
    contract hx hk (hpow.trans hrN) hβ hγ (pack r x hx') _ _ (Alphabet.sparse x hJ)
      (check_local hx') (place false) (place true)
  obtain ⟨d,hd,hd'⟩ := weight_eq hm (Nat.mul_le_mul hr hr)
  rw [hn] at hd'
  refine ⟨k,t,z*d,hk',ht,Nat.mul_pos hz hd,
    hsize.trans (Nat.pow_le_pow_right (by decide) hN),Y,hY,?_⟩
  rw [hd',← mul_assoc,← map_mul,← Nat.cast_mul] at heq
  exact heq.symm

/-- An exact integer sparse-product expression for a positive integer multiple
of the explicit Gaussian, with all of its degree-many roots simple and positive. -/
theorem explicit_gaussian : ExplicitGaussian := by
  intro x h hx hh
  have hk : K x = 100*2^19*x^2*4^x := by
    have he : 4^x = (2^x)^2 := by
      change (2^2)^x = _
      rw [← pow_mul,← pow_mul,mul_comm]
    unfold K Q R D P
    rw [he]
    ring
  exact ⟨size_bound hx (hk.trans_le hh), simple _ (by positivity)⟩

#print axioms explicit_gaussian

end
end Thirteen.Gaussian
