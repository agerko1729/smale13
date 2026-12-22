module

public import Thirteen.Contraction.Bounds
public import Thirteen.Contraction.Products
public import Thirteen.Contraction.Kernel
public import Thirteen.Contraction.Selection

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


theorem low_pos (O : Type) [Fintype O] [DecidableEq O] (m q : ℕ) :
    0 < (low O m q).card := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => none, ?_⟩
  simp [low, active]

theorem boolean : BooleanProducts := by
  intro p C
  let u := 4*p
  let m := 2*u+1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨D,hd,hsel⟩ := selection u m C
  let R := 12*D^3*m*(C+3)*u+1
  let Q := D*R
  have hr : 0 < R := Nat.succ_pos _
  have hq : 0 < Q := mul_pos hd hr
  obtain ⟨n₀,hbase⟩ := eventual u Q C R m
  let J := threshold C Q m
  refine ⟨m,J,n₀+J+(m^Q)^2*2^Q,hm, ?_⟩
  intro N hn V F _ _ _ _ I A hi c a
  obtain ⟨b,L,hbox,hsize⟩ := layout I hm (show J ≤ N by omega) (by omega) hi
  obtain ⟨E,w,z,B,he,hs,hid⟩ := kernel Q R hr
  let S : Split Q R E := ⟨w,z,B,hs,hid⟩
  let T := Tag Q m b E
  let H := scheme S L
  let M := C*N*R
  let q := C*N / D
  let t := 2^(2*N/m)
  let k := count I T Q m M q
  have hO : Fintype.card (Occ I) ≤ C*N := (occ_card I).trans_le hi.total
  have hM : Fintype.card (Occ I) * R ≤ M := Nat.mul_le_mul_right _ hO
  have hQ : M < Q*(q+1) := by
    calc
      _ < (D*(q+1))*R := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ hd) hr
      _ = _ := by dsimp only [Q]; ring
  have ht : ∀ j g, 2^(vol (H.part j) g) ≤ t := by
    intro j g
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_div_iff_mul_le hm).mpr (hsize j g)
  have hk : 0 < k := by
    unfold k count
    have h₁ := low_pos (Occ I) m q
    have h₂ : 0 < Fintype.card (Fin m → T) := by rw [tag_card]; positivity
    positivity
  refine ⟨k,t,hk,by unfold t; positivity, ?_, ?_⟩
  · have hh := hbase N (by omega)
    have hy := hsel (Occ I) N q hO (Nat.div_mul_le_self (C*N) D)
    have hz : Fintype.card (Fin m → T)^u ≤ 2^N :=
      profile_bound hr hd rfl (Nat.le_add_right _ _) he hbox
    have hv : t^u ≤ 2^N := group_bound (Nat.le_add_right _ _)
    have hc := combine (p := p) hh hy hz hv
    calc
      _ = ((Q*(C*N*R+1)*4^m)*(low (Occ I) m q).card*Fintype.card (Fin m → T)*t)^p := by
        dsimp only [k, count, M]
        ac_rfl
      _ ≤ _ := hc
  · exact products H A hm hM hQ ht hi.depends c a

end
end Thirteen.Contraction

namespace Thirteen
/-- Weighted Boolean sums with sparse incidences admit subexponential sums of
products of sparse sums. The number of factors is independent of the budget. -/
theorem booleanProducts : BooleanProducts := Contraction.boolean
end Thirteen

