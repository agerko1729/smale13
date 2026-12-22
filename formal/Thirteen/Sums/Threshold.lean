module

public import Thirteen.Alphabet.Mesh
public import Thirteen.Sums.Large

@[expose] public section

noncomputable section
namespace Thirteen.Alphabet
open Sums
open scoped BigOperators


/-- Explicit starting degree and exponent. -/
def start (x : ℕ) : ℕ := 2^(2^(4^(x+15)*x^2))
def power (x : ℕ) : ℕ := 2^(x-15)
def a₀ (x : ℕ) : ℕ := 2^(2^(16*K x))
def p₀ (x : ℕ) : ℕ := 6*power x+1
def H (x : ℕ) : ℕ := 3200*(p₀ x+1)
def F (x : ℕ) : ℕ := Denoms.cost (H x) (m x) + 2*2^(H x)+8

theorem H_le {x : ℕ} (hx : 15 ≤ x) : H x ≤ P x := by
  have hp : 0 < power x := by unfold power; positivity
  have he : P x = 32768*power x := by
    unfold P power
    rw [show 32768 = (2:ℕ)^15 by norm_num,← pow_add,Nat.add_sub_of_le hx]
  unfold H p₀
  omega

theorem K_eq (x : ℕ) : K x = 52428800*4^x*x^2 := by
  unfold K Q R D P
  rw [show (4:ℕ)^x = 2^x*2^x by rw [← mul_pow]; rfl]
  ring

theorem large_K {x : ℕ} (hx : 0 < x) : 2 ≤ K x := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := params_le hx
  have he := (params_pos hx).1
  have : 2 ≤ m x := by unfold m; omega
  omega

theorem bits_le {x : ℕ} (hx : 0 < x) : 2^(bits (K x)) ≤ a₀ x := by
  have hk := large_K hx
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  rw [show 8 = (2:ℕ)^3 by decide,show 16^(K x) = 2^(4*K x) by rw [pow_mul]; rfl,
    ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_le {h m K : ℕ} (h₂ : 2 ≤ K) (hh : h ≤ K) (hm : m ≤ K) :
    Denoms.cost h m ≤ 2^(64*K^2) := by
  have hd : Denoms.depth h ≤ 6*K := by unfold Denoms.depth; omega
  have hm' := Nat.mul_le_mul (by omega : 3+2*Denoms.depth h ≤ 14*K) hm
  unfold Denoms.cost
  rw [show 16 = (2:ℕ)^4 by decide,← pow_mul, show 4*2^(2*Denoms.depth h+1) =
    2^(3+2*Denoms.depth h) by rw [show 4 = (2:ℕ)^2 by decide,← pow_add]; congr 1; omega,
    ← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hd,hm',h₂])

theorem F_le {x : ℕ} (hx : 15 ≤ x) : F x ≤ 2^(66*(K x)^2) := by
  have hx' : 0 < x := by omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := params_le hx'
  have hk := large_K hx'
  have hh := H_le hx
  let A := 64*(K x)^2
  have hA : K x+3 ≤ A := by unfold A; nlinarith only [hk]
  have hc : Denoms.cost (H x) (m x) ≤ 2^A := cost_le hk (by omega) (by omega)
  have ha : 2^H x ≤ 2^A := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 8 ≤ 2^A := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 3 ≤ A)
  calc
    _ ≤ 4*2^A := by unfold F; omega
    _ = 2^(2+A) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold A; nlinarith only [hk])

theorem scale_cost {x : ℕ} (hx : 15 ≤ x) : 101*(F x)^2 ≤ a₀ x := by
  have hk := large_K (by omega : 0 < x)
  have he : 140*(K x)^2 ≤ 2^(16*K x) := by
    have h : K x ≤ 2^(K x) := Nat.lt_two_pow_self.le
    calc
      _ ≤ 2^8*(2^(K x))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h 2)
      _ = 2^(8+K x*2) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^7*(2^(66*(K x)^2))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (F_le hx) 2)
    _ = 2^(7+66*(K x)^2*2) := by rw [pow_add,← pow_mul]
    _ ≤ 2^(140*(K x)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hk])
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem scale_degree {x : ℕ} (hx : 15 ≤ x) : (a₀ x)^3 ≤ start x := by
  have hk := large_K (by omega : 0 < x)
  have ht : 20*K x ≤ 4^(x+15)*x^2 := by
    rw [K_eq,pow_add]
    have h := Nat.mul_le_mul_right (4^x*x^2) (by norm_num : 20*52428800 ≤ 4^15)
    simpa only [mul_comm,mul_left_comm,mul_assoc] using h
  unfold a₀ start
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2^(16*K x)*2^2 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(16*K x+2) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_budget {x d : ℕ} (hx : 15 ≤ x) (hd : start x ≤ d) :
    ∃ B k t r : ℕ, 101*(F x)^2 ≤ B ∧ B^3 ≤ d ∧
      0 < k ∧ 0 < t ∧ k*4^(m x)*t ≤ B ∧ d^(power x) < r ∧
      ∃ z : ℝ, 0 < z ∧ ∃ c : Fin k → Fin (m x) → Fin t → ℝ,
      ∃ a : Fin k → Fin (m x) → Fin t → ℕ, (∀ i j l, a i j l < B^(H x)) ∧
        Alternates (R := r) (fun i => SPS k (m x) t c (fun u v w => z * a u v w) (i.val : ℝ)) := by
  have hx' : 0 < x := by omega
  have ha : 2 ≤ a₀ x := Nat.le_self_pow (by positivity) _
  obtain ⟨B,hB,hlo,hhi⟩ := cube_scale ha ((scale_degree hx).trans hd)
  have hcost : 1600*(p₀ x+1) ≤ P x := (Nat.mul_le_mul_right _ (by decide)).trans (H_le hx)
  obtain ⟨k,t,r,hk,ht,hs,hr,hh⟩ := mesh (by omega) hcost ((bits_le hx').trans hB)
  refine ⟨B,k,t,r,(scale_cost hx).trans hB,hlo,hk,ht,hs,?_,hh⟩
  have hb₁ : 1 < B := by omega
  calc
    _ ≤ (B^6)^(power x) := Nat.pow_le_pow_left hhi _
    _ = B^(6*power x) := by rw [pow_mul]
    _ < B^(p₀ x) := Nat.pow_lt_pow_right hb₁ (by unfold p₀; omega)
    _ ≤ _ := hr

theorem large_B {x B : ℕ} (hB : 101*(F x)^2 ≤ B) : 101 ≤ B := by
  have h : 0 < F x := by unfold F; omega
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hB

theorem planar_budget {x d : ℕ} (hx : 15 ≤ x) (hd : start x ≤ d) :
    ∃ k m t R : ℕ, 0 < k ∧ 0 < m ∧ 0 < t ∧ 21*(k*8^m*t) ≤ d ∧ d^(power x) < R ∧
      ∃ c b : Fin k → Fin m → Fin t → ℝ,
        Alternates (R := R) (fun i => SPS k m t c b (i.val : ℝ)) := by
  obtain ⟨B,k,t,r,hB,hlo,hk,ht,hs,hr,_,_,c,_,_,hh⟩ := scale_budget hx hd
  have hm := (params_pos (by omega : 0 < x)).2.1
  refine ⟨k,m x,t,r,hk,hm,ht,?_,hr,c,_,hh⟩
  have hb := large_B hB
  have h₂ : 2^(m x) ≤ B := by
    calc
      _ ≤ 4^(m x) := Nat.pow_le_pow_left (by decide) _
      _ ≤ k*4^(m x) := Nat.le_mul_of_pos_left _ hk
      _ ≤ k*4^(m x)*t := Nat.le_mul_of_pos_right _ ht
      _ ≤ _ := hs
  calc
    _ = 21*((k*4^(m x)*t)*2^(m x)) := by rw [show (8:ℕ) = 4*2 by decide,mul_pow]; ring
    _ ≤ B*(B*B) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hs h₂)
    _ = B^3 := by ring
    _ ≤ _ := hlo

theorem classical_budget {x d : ℕ} (hx : 15 ≤ x) (hd : start x ≤ d) :
    ∃ Q r L R : ℕ, 101*(Q+3)*(L+1) ≤ d ∧ d^(power x) < R ∧
      ∃ f : ℝ → ℝ, ∃ X : Fin (R+1) → ℝ, Built Q r L f ∧ StrictMono X ∧
        Alternates (fun i => f (X i)) := by
  obtain ⟨B,k,t,r,hB,hlo,_,ht,hs,hr,z,hz,c,u,hu,ha⟩ := scale_budget hx hd
  have hb := large_B hB
  let h := H x
  let A := Denoms.cost h (m x)
  have hsize : k*t ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right k (by positivity))).trans hs
  obtain ⟨D,hM,hq⟩ := denoms_exist h B (by omega)
  let Q := 4 + 2*(2^h*B)
  have hQ : 4 ≤ Q := Nat.le_add_right _ _
  have hp (i : Fin h) : 2*D.p i ≤ Q :=
    (Nat.mul_le_mul_left 2 (hq i)).trans (Nat.le_add_left _ _)
  have hf := D.strong_SPS hQ hp ht c u (fun i j l => (hu i j l).trans_le hM)
  obtain ⟨X,hX,hAlt⟩ := transport_signs c u z ((m x+1)*D.bias) hz D.M D.positive ha
  refine ⟨Q,_,A*(k*t),r,?_,hr,_,X,hf,hX,hAlt⟩
  have hq' : Q+3 ≤ F x*B := by
    change 4 + 2*(2^h*B)+3 ≤ (A+2*2^h+8)*B
    rw [add_mul,add_mul,mul_assoc]
    omega
  have hl : A*(k*t)+1 ≤ F x*B := by
    change _ ≤ (A+2*2^h+8)*B
    have hh := Nat.mul_le_mul_left A hsize
    rw [add_mul,add_mul]
    omega
  calc
    _ ≤ 101*(F x*B)*(F x*B) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq') hl
    _ = (101*(F x)^2)*B^2 := by ring
    _ ≤ B*B^2 := Nat.mul_le_mul_right _ hB
    _ = B^3 := by ring
    _ ≤ _ := hlo

end Thirteen.Alphabet
