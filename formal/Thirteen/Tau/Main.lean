module

public import Thirteen.Tau.Roots
public import Thirteen.Tau.Polynomials
public import Thirteen.Growth

@[expose] public section

noncomputable section
namespace Thirteen.Tau
open scoped BigOperators

theorem integer_counterexamples : IntegerCounterexamples := by
  intro C p
  obtain ⟨k,m,t,R,hk,hm,ht,hr,c,b,ha⟩ := large_SPS C p
  have hsize : C * (k*m*t)^p < R := by
    have hpow : m ≤ 8^m := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 8) m)
    apply lt_of_le_of_lt _ hr
    gcongr
  have hx : StrictMono (fun i : Fin (R+1) => (i.val : ℝ)) := by
    intro i j h
    exact Nat.cast_lt.mpr h
  obtain ⟨P,hP,y,hy,hpos,hs⟩ := polynomial_samples c b _ hx ha
  obtain ⟨hn,hnr⟩ := count_roots (by omega) _ y hy hpos hs
  exact ⟨k,m,t,hk,hm,ht,P,hP,hn,hsize.trans_le hnr⟩

theorem real_counterexamples : RealCounterexamples :=
  real_of_integer integer_counterexamples

#print axioms integer_counterexamples
#print axioms real_counterexamples

end Thirteen.Tau
