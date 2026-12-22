module

public import Thirteen.Clique.Scale
public import Thirteen.Tree.Budget
public import Thirteen.Sums.Bounds
public import Thirteen.Cross.Main

@[expose] public section

noncomputable section
namespace Thirteen.Clique
open scoped BigOperators


theorem scale_budget {x d : ℕ} (hx : 40 ≤ x) (hd : start x ≤ d) (hn : Available) :
    ∃ B k R : ℕ, 101*(F x)^2 ≤ B ∧ B^3 ≤ d ∧
      2^k ≤ B ∧ d^(power x) < R ∧ ∃ z : ℝ, 0 < z ∧ ∃ f : ℝ → ℝ,
        Formula (Tree.grid z (B^(H x))) (order (2*x)) k f ∧ Alternates (R := R) (fun i => f i.val) := by
  have ha : 2 ≤ a₀ x := Nat.le_self_pow (by positivity) _
  obtain ⟨B,hB,hlo,hhi⟩ := Sums.cube_scale ha ((scale_degree x).trans hd)
  obtain ⟨k,r,hs,hr,hh⟩ := mesh hn hx (cost_le hx).1 ((bits_le x).trans hB)
  refine ⟨B,k,r,(scale_cost x).trans hB,hlo,hs,?_,hh⟩
  have hb₁ : 1 < B := by omega
  calc
    _ ≤ (B^6)^(power x) := Nat.pow_le_pow_left hhi _
    _ = B^(6*power x) := by rw [pow_mul]
    _ < B^(p₀ x) := Nat.pow_lt_pow_right hb₁ (by unfold p₀; omega)
    _ ≤ _ := hr

theorem large_B {x B : ℕ} (hB : 101*(F x)^2 ≤ B) : 101 ≤ B ∧ F x ≤ B := by
  have h : 0 < F x := by unfold F; positivity
  constructor
  · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hB
  · exact ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide))).trans hB

theorem planar_budget {x d : ℕ} (hx : 40 ≤ x) (hd : start x ≤ d) (hn : Available) :
    ∃ L R : ℕ, 6*L+3 ≤ d ∧ d^(power x) < R ∧ ∃ f : ℝ → ℝ,
      Word.Builds L f ∧ Alternates (R := R) (fun i => f i.val) := by
  obtain ⟨B,k,r,hB,hlo,hs,hr,z,hz,f,hf,hh⟩ := scale_budget hx hd hn
  obtain ⟨hb,hF⟩ := large_B hB
  refine ⟨_,r,?_,hr,f,hf.planar.unweight,hh⟩
  have he : 9*2^(10*order (2*x)) ≤ F x := (Nat.le_add_left _ _).trans (growth_le hx)
  have hp : 0 < length (order (2*x)) k := by unfold length; positivity
  calc
    _ ≤ 9*length (order (2*x)) k := by omega
    _ = 9*2^(10*order (2*x))*2^k := by rw [length,pow_add,mul_assoc]
    _ ≤ B*B := Nat.mul_le_mul (he.trans hF) hs
    _ ≤ B^3 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := hlo


theorem classical_budget {x d : ℕ} (hx : 40 ≤ x) (hd : start x ≤ d) (hn : Available) :
    ∃ Q r L R : ℕ, 101*(Q+3)*(L+1) ≤ d ∧ d^(power x) < R ∧
      ∃ f : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ, Sums.Built Q r L f ∧ StrictMono X ∧
        Alternates (fun i => f (X i)) := by
  obtain ⟨B,k,r,hB,hlo,hs,hr,z,hz,f,hf,ha⟩ := scale_budget hx hd hn
  have hb := (large_B hB).1
  let h := H x
  let A := 2^(10*depth h (order (2*x)))
  obtain ⟨D,hM,hq⟩ := Sums.denoms_exist h B (by omega)
  let Q := 4 + 2*(2^h*B)
  have hQ : 4 ≤ Q := Nat.le_add_right _ _
  have hp (i : Fin h) : 2*D.p i ≤ Q :=
    (Nat.mul_le_mul_left 2 (hq i)).trans (Nat.le_add_left _ _)
  have hv := Formula.classical D hQ hp hf hz (fun _ ⟨u,hu,he⟩ => ⟨u,hu.trans_le hM,he⟩)
  have hh := hv.weighted 0 (by simp)
  rw [add_zero,length,pow_add] at hh
  have hm := D.positive
  obtain ⟨X,hX,hAlt⟩ := Tree.shifted (by positivity : 0 < z*D.M) ha (bias D.bias (order (2*x)))
  refine ⟨Q,_,A*2^k,r,?_,hr,_,X,hh,hX,hAlt⟩
  have ht : A+2*2^h+8 ≤ F x := (Nat.le_add_right _ _).trans (growth_le hx)
  have hFB : (A+2*2^h+8)*B ≤ F x*B := Nat.mul_le_mul_right _ ht
  have hq' : Q+3 ≤ F x*B := by
    apply le_trans _ hFB
    unfold Q
    rw [add_mul,add_mul,mul_assoc]
    omega
  have hl : A*2^k+1 ≤ F x*B := by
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

theorem available : Available := Cross.cross

theorem planar_use {x d : ℕ} (hx : 40 ≤ x) (hd : start x ≤ d) :
    ∃ N : ℕ, d^(power x) < N ∧ Robust.ManyCycles d N := by
  obtain ⟨L,R,hs,hr,f,hf,hAlt⟩ := planar_budget hx hd available
  let X : Fin (R+1) → ℝ := fun i => i.val
  have hm : StrictMono X := fun _ _ h => Nat.cast_lt.mpr h
  obtain ⟨w,hw,Y,hY,hsg⟩ := hf.realize X
  have ha := Word.tube_alternates hAlt hsg
  have hp : 0 < w.length := by
    cases w with
    | cons _ _ => simp
    | nil =>
      let i : Fin R := ⟨0,by omega⟩
      have he : X i.castSucc = Y i.castSucc := hY _
      have h : (Y i.castSucc-X i.castSucc)*(Y i.succ-X i.succ) < 0 := ha i
      rw [he,sub_self,zero_mul] at h
      exact (lt_irrefl _ h).elim
  obtain ⟨F,hF⟩ := realize_pulses w hp X Y hm hY ha
  exact ⟨R,hr,Robust.traces_many F hm hF (by omega)⟩

open Classic in
theorem classical_use {x d : ℕ} (hx : 40 ≤ x) (hd : start x ≤ d) :
    ∃ N : ℕ, d^(power x) < N ∧ Classic.ManyInteger d N := by
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := classical_budget hx hd available
  obtain ⟨a,ha,hlo,ho,hhi⟩ := odd_room hcost
  obtain ⟨U,V,hU,hV,hUd,hVd,A,B,hA,hB,halt⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  obtain ⟨F,μ,hμ,hdeg,hcoeff,hflat,hp⟩ := realize_flat_words ho ha U V hU hV hUd hVd
    Z A B hz (Real.exp_pos _) hA hB halt
  exact ⟨R,hR,paired_integer hdeg hcoeff hlo ho hμ hflat hp hhi⟩

end Thirteen.Clique
