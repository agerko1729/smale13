module

public import Thirteen.Tree.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Tree
open scoped BigOperators

open Recurse (Computed)
open Sums (Denoms Built)

theorem scale_budget {x d : ℕ} (hx : 16 ≤ x) (hd : start x ≤ d) (hn : Network x) :
    ∃ B k R : ℕ, 101*(F x)^2 ≤ B ∧ B^3 ≤ d ∧
      0 < k ∧ k ≤ B ∧ d^(power x) < R ∧ ∃ z : ℝ, 0 < z ∧ ∃ f : ℝ → ℝ,
        Computed (grid z (B^(H x))) x k f ∧ Alternates (R := R) (fun i => f i.val) := by
  have ha : 2 ≤ a₀ x := Nat.le_self_pow (by positivity) _
  obtain ⟨B,hB,hlo,hhi⟩ := Sums.cube_scale ha ((scale_degree hx).trans hd)
  have hc : 6400*(p₀ x+1) ≤ 2^x := by
    have hh := H_le hx
    rw [H,← mul_assoc] at hh
    exact hh
  obtain ⟨k,r,hk,hs,hr,hh⟩ := mesh hx hc ((bits_le (by omega)).trans hB) hn
  refine ⟨B,k,r,(scale_cost hx).trans hB,hlo,hk,hs,?_,hh⟩
  have hb₁ : 1 < B := by omega
  calc
    _ ≤ (B^6)^(power x) := Nat.pow_le_pow_left hhi _
    _ = B^(6*power x) := by rw [pow_mul]
    _ < B^(p₀ x) := Nat.pow_lt_pow_right hb₁ (by unfold p₀; omega)
    _ ≤ _ := hr

theorem large_B {x B : ℕ} (hB : 101*(F x)^2 ≤ B) : 101 ≤ B ∧ F x ≤ B := by
  have h : 0 < F x := by unfold F; omega
  constructor
  · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hB
  · exact ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide))).trans hB

theorem planar_budget {x d : ℕ} (hx : 16 ≤ x) (hd : start x ≤ d) (hn : Network x) :
    ∃ L R : ℕ, 6*L+3 ≤ d ∧ d^(power x) < R ∧ ∃ f : ℝ → ℝ,
      Word.Builds L f ∧ Alternates (R := R) (fun i => f i.val) := by
  obtain ⟨B,k,r,hB,hlo,hk,hs,hr,z,hz,f,hf,hh⟩ := scale_budget hx hd hn
  obtain ⟨hb,hF⟩ := large_B hB
  refine ⟨_,r,?_,hr,f,(word hf).unweight,hh⟩
  have he : 21*8^(64*x) ≤ F x := by unfold F; omega
  have hp : 0 < 8^(64*x)*k := by positivity
  calc
    _ ≤ (21*8^(64*x))*k := by
      rw [mul_assoc 3,mul_assoc 21]
      omega
    _ ≤ B*B := Nat.mul_le_mul (he.trans hF) hs
    _ ≤ B^3 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := hlo


theorem shifted {R : ℕ} {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (ha : Alternates (R := R) (fun i => f i.val)) (a : ℝ) :
    ∃ X : Fin (R+1) → ℝ, StrictMono X ∧
      Alternates (fun i => Sums.shift a (fun s => f (s/z)) (X i)) := by
  let X := fun i : Fin (R+1) => z*i.val
  have hx : StrictMono X := fun _ _ hij => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hz
  refine ⟨X,hx,?_⟩
  intro i
  dsimp only [Sums.shift,X]
  rw [mul_div_cancel_left₀ _ hz.ne',mul_div_cancel_left₀ _ hz.ne',mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (ha i)

theorem classical_budget {x d : ℕ} (hx : 16 ≤ x) (hd : start x ≤ d) (hn : Network x) :
    ∃ Q r L R : ℕ, 101*(Q+3)*(L+1) ≤ d ∧ d^(power x) < R ∧
      ∃ f : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ, Built Q r L f ∧ StrictMono X ∧
        Alternates (fun i => f (X i)) := by
  obtain ⟨B,k,r,hB,hlo,_,hs,hr,z,hz,f,hf,ha⟩ := scale_budget hx hd hn
  have hb := (large_B hB).1
  let h := H x
  let A := cost h x
  obtain ⟨D,hM,hq⟩ := Sums.denoms_exist h B (by omega)
  let Q := 4 + 2*(2^h*B)
  have hQ : 4 ≤ Q := Nat.le_add_right _ _
  have hp (i : Fin h) : 2*D.p i ≤ Q :=
    (Nat.mul_le_mul_left 2 (hq i)).trans (Nat.le_add_left _ _)
  have hv := classical D hQ hp hf hz (fun _ ⟨u,hu,he⟩ => ⟨u,hu.trans_le hM,he⟩)
  have hh := hv.weighted 0 (by simp)
  rw [add_zero] at hh
  have hm := D.positive
  obtain ⟨X,hX,hAlt⟩ := shifted (by positivity : 0 < z*D.M) ha (bias D.bias x)
  refine ⟨Q,_,A*k,r,?_,hr,_,X,hh,hX,hAlt⟩
  have hFB : (A+2*2^h+8)*B ≤ F x*B := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hq' : Q+3 ≤ F x*B := by
    apply le_trans _ hFB
    unfold Q
    rw [add_mul,add_mul,mul_assoc]
    omega
  have hl : A*k+1 ≤ F x*B := by
    apply le_trans _ hFB
    have he := Nat.mul_le_mul_left A hs
    rw [add_mul,add_mul]
    omega
  calc
    _ ≤ 101*(F x*B)*(F x*B) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq') hl
    _ = (101*(F x)^2)*B^2 := by ring
    _ ≤ B*B^2 := Nat.mul_le_mul_right _ hB
    _ = B^3 := by ring
    _ ≤ _ := hlo

end Thirteen.Tree
