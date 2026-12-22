module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Thirteen.Sums
open scoped BigOperators

structure Denoms (h : ℕ) where
  p : Fin h → ℕ
  odd : ∀ i, Odd (p i)
  pos : ∀ i, 0 < p i
  cop : ∀ {i j}, i ≠ j → Nat.Coprime (p i) (p j)

namespace Denoms
variable {h : ℕ} (D : Denoms h)
def M := ∏ i, D.p i
def block (i : Fin h) := ∏ j ∈ Finset.univ.erase i, D.p j
def enc (x : ∀ i, Fin (D.p i)) := ∑ i, (x i).val * D.block i

theorem positive : 0 < D.M := Finset.prod_pos fun i _ => D.pos i
theorem factor (i : Fin h) : D.p i * D.block i = D.M :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ _)

theorem cop_block (i : Fin h) : (D.p i).Coprime (D.block i) := by
  have aux (s : Finset (Fin h)) (hi : i ∉ s) : (D.p i).Coprime (∏ j ∈ s, D.p j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hne : i ≠ j := fun h => hi (h.symm ▸ Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hj]
      exact (D.cop hne).mul_right (ih (fun hh => hi (Finset.mem_insert_of_mem hh)))
  exact aux _ (by simp)

theorem enc_mod (x : ∀ i, Fin (D.p i)) (i : Fin h) :
    Nat.ModEq (D.p i) (D.enc x) ((x i).val * D.block i) := by
  let v := fun j => (x j).val * D.block j
  have hd : D.p i ∣ ∑ j ∈ Finset.univ.erase i, v j := by
    apply Finset.dvd_sum
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hdiv : D.p i ∣ D.block j := Finset.dvd_prod_of_mem D.p (by simp [hij])
    exact dvd_mul_of_dvd_right hdiv _
  change Nat.ModEq _ (∑ j, v j) (v i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact Nat.add_modEq_left_iff.mpr hd

def val (x : ∀ i, Fin (D.p i)) : Fin D.M :=
  ⟨D.enc x % D.M,Nat.mod_lt _ D.positive⟩

theorem val_bijective : Function.Bijective D.val := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp only [Fintype.card_pi,Fintype.card_fin]; rfl⟩
  intro x y hxy
  have he : Nat.ModEq D.M (D.enc x) (D.enc y) := congrArg Fin.val hxy
  funext i
  apply Fin.ext
  have hd : D.p i ∣ D.M := ⟨D.block i,(D.factor i).symm⟩
  have hm := (D.enc_mod x i).symm.trans ((he.of_dvd hd).trans (D.enc_mod y i))
  exact (hm.cancel_right_of_coprime (D.cop_block i)).eq_of_lt_of_lt (x i).isLt (y i).isLt

theorem digits (a : ℕ) (ha : a < D.M) :
    ∃ x : ∀ i, Fin (D.p i), ∃ H : ℕ, H ≤ h ∧
      ∑ i, ((x i).val : ℝ) / D.p i = (a : ℝ)/D.M + H := by
  obtain ⟨x,hx⟩ := D.val_bijective.2 ⟨a,ha⟩
  let H := D.enc x / D.M
  have he : D.enc x = a + D.M * H := by
    have he' : D.enc x % D.M = a := congrArg Fin.val hx
    rw [← he',Nat.mod_add_div]
  have hM : 0 < (D.M : ℝ) := by exact_mod_cast D.positive
  have hk (i : Fin h) : ((x i).val : ℝ)/D.p i = (↑((x i).val * D.block i) : ℝ)/D.M := by
    have hp : 0 < (D.p i : ℝ) := by exact_mod_cast D.pos i
    have hf : (D.p i : ℝ) * D.block i = D.M := by exact_mod_cast D.factor i
    rw [Nat.cast_mul, div_eq_div_iff hp.ne' hM.ne',← hf]
    ring
  have hs : ∑ i, ((x i).val : ℝ) / D.p i = (a : ℝ)/D.M + H := by
    simp_rw [hk]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← Nat.cast_sum, ← enc, he, Nat.cast_add, Nat.cast_mul]
    field_simp
  refine ⟨x,H,?_,hs⟩
  have hle : ∑ i, ((x i).val : ℝ) / D.p i ≤ (h : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin h, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (div_le_one (Nat.cast_pos.mpr (D.pos i))).mpr (Nat.cast_le.mpr (x i).isLt.le)
      _ = _ := by simp
  rw [hs] at hle
  have hnon : 0 ≤ (a : ℝ)/D.M := by positivity
  exact_mod_cast (show (H : ℝ) ≤ (h : ℝ) by linarith)

end Denoms

/-- Widely spaced prime intervals are convenient when the number of
denominators is fixed. Their largest element grows linearly in B. -/
theorem denoms_exist (h B : ℕ) (hB : 2 ≤ B) :
    ∃ D : Denoms h, B^h ≤ D.M ∧ ∀ i, D.p i ≤ 2^h*B := by
  have hp (i : Fin h) : ∃ q : ℕ, q.Prime ∧ 2^i.val * B < q ∧ q ≤ 2^(i.val+1)*B := by
    obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^i.val*B) (by positivity)
    exact ⟨q,hq,hlo,by simpa [pow_succ',mul_assoc] using hhi⟩
  choose q hq hlo hhi using hp
  have hl (i : Fin h) : B < q i :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt (hlo i)
  have hmono : StrictMono q := by
    intro i j hij
    have he : i.val+1 ≤ j.val := hij
    exact ((hhi i).trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) he))).trans_lt
      (hlo j)
  let D : Denoms h := ⟨q,fun i => (hq i).odd_of_ne_two (hB.trans_lt (hl i)).ne',
    fun i => (hq i).pos, fun {i j} he =>
      (Nat.coprime_primes (hq i) (hq j)).mpr (hmono.injective.ne he)⟩
  refine ⟨D,?_,fun i => (hhi i).trans
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) i.isLt))⟩
  change B^h ≤ ∏ i, q i
  calc
    _ = ∏ _i : Fin h, B := by simp
    _ ≤ _ := Finset.prod_le_prod (fun i _ => (hl i).le)

end Thirteen.Sums
