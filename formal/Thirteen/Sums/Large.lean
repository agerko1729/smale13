module

public import Thirteen.Sums.Assembly
public import Thirteen.Sums.Mesh

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

/-- Slopes on an integer mesh are tested at geometrically rescaled inputs. -/
theorem transport_signs {k m t R : ℕ} (c : Fin k → Fin m → Fin t → ℝ)
    (u : Fin k → Fin m → Fin t → ℕ) (z a : ℝ) (hz : 0 < z) (M : ℕ) (hM : 0 < M)
    (ha : Alternates (R := R) (fun i => SPS k m t c (fun i j l => z * u i j l) (i.val : ℝ))) :
    ∃ X : Fin (R+1) → ℝ, StrictMono X ∧
      Alternates (fun i => shift a (SPS k m t c (fun i j l => (u i j l : ℝ)/M)) (X i)) := by
  let X := fun i : Fin (R+1) => z*(M : ℝ)*i.val
  have hp : 0 < z*(M : ℝ) := by positivity
  have hx : StrictMono X := fun _ _ hij => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hp
  let f := SPS k m t c (fun i j l => (u i j l : ℝ)/M)
  let g := SPS k m t c (fun i j l => z * u i j l)
  have he (i : Fin (R+1)) : f (X i) = g i.val := by
    have hu (b : ℕ) : (b : ℝ)/M * X i = (z*b)*i.val := by
      unfold X
      field_simp
    simp only [f,g,SPS,hu]
  refine ⟨X,hx,?_⟩
  intro i
  change (mode a _ * f (X i.castSucc)) * (mode a _ * f (X i.succ)) < 0
  rw [he,he,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (ha i)

theorem built_scale (p : ℕ) :
    ∃ F b₀ : ℕ, ∀ B ≥ b₀, ∃ Q r L R : ℕ, Q+3 ≤ F*B ∧ L+1 ≤ F*B ∧ B^p ≤ R ∧
      ∃ f : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ, Built Q r L f ∧ StrictMono X ∧
        Alternates (fun i => f (X i)) := by
  let h := 3200*(p+1)
  obtain ⟨m,b₀,_,hs⟩ := mesh_SPS p
  let A := Denoms.cost h m
  refine ⟨A+2*2^h+8,b₀+2,?_⟩
  intro B hB
  obtain ⟨k,t,R,_,ht,hsize,hR,z,hz,c,u,hu,ha⟩ := hs B (by omega)
  obtain ⟨D,hM,hq⟩ := denoms_exist h B (by omega)
  let Q := 4 + 2*(2^h*B)
  have hQ : 4 ≤ Q := Nat.le_add_right _ _
  have hp (i : Fin h) : 2*D.p i ≤ Q :=
    (Nat.mul_le_mul_left 2 (hq i)).trans (Nat.le_add_left _ _)
  have hf := D.strong_SPS hQ hp ht c u (fun i j l => (hu i j l).trans_le hM)
  obtain ⟨X,hX,hAlt⟩ := transport_signs c u z ((m+1)*D.bias) hz D.M D.positive ha
  refine ⟨Q,_,A*(k*t),R,?_,?_,hR,_,X,hf,hX,hAlt⟩
  · unfold Q
    rw [add_mul,add_mul,mul_assoc]
    omega
  · have hh := Nat.mul_le_mul_left A hsize
    rw [add_mul,add_mul]
    omega

theorem cube_scale {a d : ℕ} (ha : 2 ≤ a) (hd : a^3 ≤ d) :
    ∃ B : ℕ, a ≤ B ∧ B^3 ≤ d ∧ d ≤ B^6 := by
  have h : ∃ n : ℕ, d < (n+1)^3 := by
    refine ⟨d, (Nat.lt_succ_self d).trans_le ?_⟩
    exact Nat.le_self_pow (by decide) _
  let B := Nat.find h
  have hB : d < (B+1)^3 := Nat.find_spec h
  have hle : a ≤ B := by
    by_contra! hn
    have := Nat.pow_le_pow_left (by omega : B+1 ≤ a) 3
    omega
  have hl : (B-1+1)^3 ≤ d :=
    le_of_not_gt (Nat.find_min h (by change B-1 < B; omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ B)] at hl
  refine ⟨B,hle,hl,hB.le.trans ?_⟩
  calc
    _ ≤ (B^2)^3 := Nat.pow_le_pow_left (by nlinarith : B+1 ≤ B^2) 3
    _ = _ := by rw [← pow_mul]

/-- Cancellation and large denominators together use at most the allowed
classical degree. This statement is independent of the excursion realization. -/
theorem built_superpoly (C p : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ Q r L R : ℕ,
      100*(Q+3)*(L+1) ≤ d ∧ C*d^p < R ∧
      ∃ f : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ, Built Q r L f ∧ StrictMono X ∧
        Alternates (fun i => f (X i)) := by
  obtain ⟨F,b₀,hs⟩ := built_scale (6*p+1)
  let a := 100*F^2+C+b₀+2
  refine ⟨a^3,fun d hd => ?_⟩
  obtain ⟨B,hB,hlo,hhi⟩ := cube_scale (by unfold a; omega) hd
  unfold a at hB
  obtain ⟨Q,r,L,R,hq,hl,hR,hf⟩ := hs B (by omega)
  refine ⟨Q,r,L,R,?_,?_,hf⟩
  · calc
      _ ≤ 100*(F*B)*(F*B) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hl
      _ = (100*F^2)*B^2 := by ring
      _ ≤ B*B^2 := Nat.mul_le_mul_right _ (by omega)
      _ = B^3 := by ring
      _ ≤ _ := hlo
  · have hb : 0 < B := by omega
    calc
      _ ≤ C*(B^6)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)
      _ < B*(B^6)^p := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B^(6*p+1) := by rw [pow_succ' B (6*p),pow_mul]
      _ ≤ _ := hR

end Thirteen.Sums
