module

public import Thirteen.Gaussian.Product
public import Thirteen.Alphabet.Size

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section

open Alphabet
open Contraction (vol slope threshold layout Split Tag scheme Occ occ_card low low_pos
  group_bound combine)
open Sums (selection_size tag_size sharp_tail kernel_size)


/-- Rational separation and clearing a common denominator preserve the packed size bound. -/
theorem contract {x h N : ℕ} (hx : 10 ≤ x) (hK : K x ≤ h)
    (hα : 2^(K x) ≤ N) (hβ : 80*h^2 ≤ N*x) (hγ : N*x ≤ 2^(6*h))
    {V U F : Type} [Fintype U] [DecidableEq U] [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (p : Pack V U x) (I : F → Finset U) (A : F → (V → Bool) → ℤ)
    (hi : SparseIncidence N 1 (threshold 1 (Q x) (m x)) U F I (fun _ _ => 0))
    (ha : ∀ f y z, (∀ v, p.block v ∈ I f → y v = z v) → A f y = A f z)
    (c a : V → ℕ) :
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ (k*4^(m x)*t)^(P x) ≤ 2^(N*x) ∧
      ∃ z : ℕ, 0 < z ∧ ∃ Y : Fin k → Fin (m x) → Polynomial ℤ,
        (∀ i j, (Y i j).support.card ≤ t) ∧
        Polynomial.C (z:ℤ) * weightSum c a A = ∑ i, ∏ j, Y i j := by
  have hx' : 0 < x := by omega
  obtain ⟨hp,hm,hd,hr,hq,_⟩ := params_pos hx'
  obtain ⟨hj,hj'⟩ := layout_size hx
  obtain ⟨hsel,htag⟩ := size_bounds hx
  let u := 4*P x
  obtain ⟨b,L,hbox,hsize⟩ := layout I hm (hj.trans hα) (hj'.trans hα) hi
  obtain ⟨E,w,z,B,he,hs,hid⟩ := kernel_size (Q x) (R x)
  have he' : E*2^(64*x) ≤ 2*2^(Q x) := he ▸ sharp_tail (64*x) (D x) hd
  let S : Split (Q x) (R x) E := ⟨w,z,B,hs,hid⟩
  let T := Tag (Q x) (m x) b E
  let H := scheme S L
  let M := N*R x
  let q := N / D x
  let t := 2^(2*(N*x)/m x)
  let k := count I T x (Q x) (m x) M q
  have hO : Fintype.card (Occ I) ≤ N := by simpa only [occ_card,one_mul] using hi.total
  have hM : Fintype.card (Occ I) * R x ≤ M := Nat.mul_le_mul_right _ hO
  have hQ : M < Q x*(q+1) := by
    calc
      _ < (D x*(q+1))*R x := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ _ hd) hr
      _ = _ := by unfold Q; ring
  have ht : ∀ j g, 2^(vol (H.part j ∘ p.block) g) ≤ t := by
    intro j g
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      _ ≤ (vol (H.part j) g*x)*m x := Nat.mul_le_mul_right _ (packed_size p (H.part j) g)
      _ = (vol (H.part j) g*m x)*x := by ring
      _ ≤ (2*N)*x := Nat.mul_le_mul_right _ (hsize j g)
      _ = _ := mul_assoc ..
  have hk : 0 < k := by
    unfold k count
    have h₁ := low_pos (Occ I) (m x*2^x) q
    have h₂ : 0 < Fintype.card (Fin (m x) → Label x → T) := Fintype.card_pos
    positivity
  refine ⟨k,t,hk,by unfold t; positivity, ?_, ?_⟩
  · have hn : N ≤ N*x := Nat.le_mul_of_pos_right _ hx'
    have hh : (Q x*(N*R x+1)*4^m x)^u ≤ 2^(N*x) := by
      apply le_trans _ (base_size hx' hK hβ hγ)
      unfold u
      gcongr
    have hlow : (8*x)*q*(u*2) ≤ N*x := by
      rw [show (8*x)*q*(u*2) = q*D x*x by unfold u D; ring]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hy := selection_size hsel (hO.trans hn) hlow
    have hz : Fintype.card (Fin (m x) → Label x → T)^u ≤ 2^(N*x) := by
      calc
        _ = Fintype.card (Fin (m x) → T)^(u*2^x) := by
          simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
          congr 1
          ring
        _ ≤ 2^N := tag_size hbox he' htag
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
    have hv : t^u ≤ 2^(N*x) := group_bound (by unfold m u; omega)
    have hc := combine (p := P x) hh hy hz hv
    calc
      _ = ((Q x*(N*R x+1)*4^m x)*(low (Occ I) (m x*2^x) q).card*Fintype.card (Fin (m x) → Label x → T)*t)^(P x) := by
        dsimp only [k, count, M]
        ac_rfl
      _ ≤ _ := hc
  · obtain ⟨p',L',ht',hl⟩ := separate p H (fun f y => (A f y:ℚ)) hm hM hQ ht
      (fun f y z h => congrArg (fun t : ℤ => (t:ℚ)) (ha f y z h))
    exact integer_product c a p' L' A ht' hl



end
end Thirteen.Gaussian
