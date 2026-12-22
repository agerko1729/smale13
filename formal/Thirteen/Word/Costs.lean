module

public import Thirteen.Word.Main

@[expose] public section

noncomputable section
namespace Thirteen.Word

open scoped BigOperators

variable {L : ℕ} {ι : Type*} {F : ι → ℝ → ℝ}

theorem strong_prod_four (s : Finset ι) (hL : 3 ≤ L) (hf : ∀ i, Strong L (F i)) :
    Strong (L*4^s.card) (fun x => ∏ i ∈ s, F i x) := by
  classical
  have aux (s : Finset ι) : s.Nonempty →
      ∃ m, Strong m (fun x => ∏ i ∈ s, F i x) ∧ m + 2*L ≤ L*4^s.card := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      intro _
      by_cases h : s.Nonempty
      · obtain ⟨m, hm, hh⟩ := ih h
        refine ⟨4*(L+m), by simpa [ha] using (hf a).mul hm, ?_⟩
        rw [Finset.card_insert_of_notMem ha, pow_succ, ← Nat.mul_assoc]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        refine ⟨L, by simpa using hf a, ?_⟩
        simp
        omega
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hl⟩ := aux s hs
    exact hm.mono (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa using strong_one.mono hL

theorem strong_prod_pow (s : Finset ι) (hL : 3 ≤ L) (hf : ∀ i, Strong L (F i))
    {m : ℕ} (hm : s.card ≤ 2^m) :
    Strong (L*8^m) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h] using strong_one.mono hL
    have hc := Finset.card_pos.mpr h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show s.card = 1 by simpa using
      (le_antisymm hm hc))
    simpa [ha] using hf a
  | succ m ih =>
    rw [pow_succ] at hm ⊢
    by_cases h : s.card ≤ 2^m
    · exact (ih s h).mono (by rw [← Nat.mul_assoc]; omega)
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (show 2^m ≤ s.card by omega)
    have hd : (s \ t).card ≤ 2^m := by rw [Finset.card_sdiff_of_subset ht, hc]; omega
    have hu := (ih (s \ t) hd).mul (ih t hc.le)
    simp only [Finset.prod_sdiff ht] at hu
    exact hu.mono (by rw [← Nat.mul_assoc]; omega)

theorem cover_by_pow {m : ℕ} (hm : 0 < m) : ∃ n : ℕ, m ≤ 2^n ∧ 2^n ≤ 2*m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · exact ⟨0, by simp [h], by simp [h]⟩
    obtain ⟨n, hn, hn'⟩ := ih (by omega)
    by_cases hi : m < 2^n
    · exact ⟨n, by omega, by omega⟩
    · exact ⟨n+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

theorem strong_prod_cubic (s : Finset ι) (hL : 3 ≤ L) (hf : ∀ i, Strong L (F i))
    (hs : 0 < s.card) :
    Strong (L * (2*s.card)^3) (fun x => ∏ i ∈ s, F i x) := by
  obtain ⟨m, hm, hn⟩ := cover_by_pow hs
  apply (strong_prod_pow s hL hf hm).mono
  apply Nat.mul_le_mul_left
  have he : 8^m = (2^m)^3 := by
    calc
      _ = (2^3)^m := by norm_num
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [he]
  gcongr

theorem sps_builds_both {k m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (c b : Fin k → Fin m → Fin t → ℝ) :
    Builds (min (3*k*t*4^m) (24*k*t*m^3)) (SPS k m t c b) := by
  let F := fun i j x => ∑ a, c i j a * Real.exp (b i j a * x)
  have hf (i : Fin k) (j : Fin m) : Strong (3*t) (F i j) := by
    simpa [F] using strong_sum Finset.univ (fun a => strong_atom (c i j a) (b i j a))
  rcases le_total (3*k*t*4^m) (24*k*t*m^3) with h | h
  · rw [min_eq_left h]
    have hg (i : Fin k) : Strong (3*t*4^m) (fun x => ∏ j, F i j x) := by
      simpa using strong_prod_four Finset.univ (show 3 ≤ 3*t by omega) (hf i)
    have hp := (strong_sum Finset.univ hg).unweight
    rw [Finset.card_fin, show 3*t*4^m*k = 3*k*t*4^m by ring] at hp
    exact hp
  · rw [min_eq_right h]
    have hg (i : Fin k) : Strong (3*t*(2*m)^3) (fun x => ∏ j, F i j x) := by
      simpa using strong_prod_cubic Finset.univ (show 3 ≤ 3*t by omega) (hf i)
        (by simpa using hm)
    have hp := (strong_sum Finset.univ hg).unweight
    rw [Finset.card_fin, show 3*t*(2*m)^3*k = 24*k*t*m^3 by ring] at hp
    exact hp

end Thirteen.Word

namespace Thirteen

theorem realize_word_both {k m t R : ℕ} (_hk : 0 < k) (hm : 0 < m) (ht : 0 < t)
    (c b : Fin k → Fin m → Fin t → ℝ) (X : Fin (R+1) → ℝ)
    (ha : Alternates (fun i => SPS k m t c b (X i))) :
    ∃ w : List Stage, w.length ≤ min (3*k*t*4^m) (24*k*t*m^3) ∧
      ∃ Y : Fin (R+1) → ℝ, (∀ i, Flights w (X i) (Y i)) ∧
        Alternates (fun i => Y i-X i) := by
  obtain ⟨w, hw, Y, hy, he⟩ := (Word.sps_builds_both hm ht c b).realize X
  exact ⟨w, hw, Y, hy, Word.tube_alternates ha he⟩

#print axioms realize_word_both

end Thirteen
