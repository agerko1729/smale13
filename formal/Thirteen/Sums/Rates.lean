module

public import Thirteen.Contraction.Main

@[expose] public section

noncomputable section
namespace Thirteen.Contraction
open scoped BigOperators
section


variable {V G : Type} [Fintype V] [Fintype G] [DecidableEq V] [DecidableEq G]
  (p : V → G)

/- Extends the contraction argument to preserve any property of the raw
subset-sum slopes, including their integer mesh and exponential range. -/

variable {Z : ℝ → Prop}

theorem padZ {U : Type} [Fintype U] (c b : U → ℝ) {t : ℕ}
    (ht : Fintype.card U ≤ t) (hz : Z 0) (hb : ∀ x, Z (b x)) :
    ∃ a d : Fin t → ℝ, (∀ i, Z (d i)) ∧ ∀ s, ∑ u, c u * Real.exp (b u * s) =
      ∑ i, a i * Real.exp (d i * s) := by
  classical
  let e : U ↪ Fin t := Classical.choice
    (Function.Embedding.nonempty_of_card_le (β := Fin t) (by simpa using ht))
  let add (c : U → ℝ) (i : Fin t) := ∑ u, if e u = i then c u else 0
  have he (u : U) : add b (e u) = b u := by simp [add, e.injective.eq_iff]
  have hz' (i : Fin t) : Z (add b i) := by
    by_cases hi : ∃ u, e u = i
    · obtain ⟨u,rfl⟩ := hi
      rw [he]
      exact hb _
    · push Not at hi
      simpa [add,hi] using hz
  refine ⟨add c, add b, hz', fun s => ?_⟩
  simp only [show add c = fun i => ∑ u, if e u = i then c u else 0 from rfl,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [he]


theorem separateZ (L : G → (V → Bool) → ℝ) (c b : V → ℝ) {t : ℕ}
    (ht : ∀ g, 2^(vol p g) ≤ t) (hz : Z 0) (hb : ∀ x, Z (slope b x)) :
    ∃ a d : G → Fin t → ℝ, (∀ g i, Z (d g i)) ∧ ∀ s,
      (∑ x, (∏ g, L g (restrict p g x)) * mono c b x s) =
        ∏ g, ∑ i, a g i * Real.exp (d g i * s) := by
  have h (g : G) := padZ
    (fun x : Part p g => L g (expand p g x) * scale c (expand p g x))
    (fun x : Part p g => slope b (expand p g x)) ((card_part p g).trans_le (ht g))
    hz (fun x => hb (expand p g x))
  choose a d hz' hd using h
  refine ⟨a, d, hz', fun s => ?_⟩
  conv_lhs =>
    enter [2, x]
    rw [mono_sep p, ← Finset.prod_mul_distrib]
  rw [separate_sum p (fun g x => L g x * mono c b x s)]
  simp only [mono_exp, ← mul_assoc, hd]

theorem assembleZ {F U : Type} [Fintype F] [Fintype U] {m t : ℕ}
    (part : U → V → Fin m) (A : F → (V → Bool) → ℝ)
    (L : U → Fin m → (V → Bool) → ℝ)
    (h : ∀ x, (∏ f, A f x) = ∑ u, ∏ g, L u g (restrict (part u) g x))
    (ht : ∀ u g, 2^(vol (part u) g) ≤ t) (c b : V → ℝ)
    (hz : Z 0) (hb : ∀ x, Z (slope b x)) :
    ∃ a d : Fin (Fintype.card U) → Fin m → Fin t → ℝ,
      (∀ i j l, Z (d i j l)) ∧ weighted V F A c b = SPS (Fintype.card U) m t a d := by
  choose a d hz' hd using fun u => separateZ (part u) (L u) c b (ht u) hz hb
  let e := Fintype.equivFin U
  refine ⟨fun i => a (e.symm i), fun i => d (e.symm i),fun i => hz' (e.symm i),?_⟩
  funext s
  unfold weighted SPS
  change (∑ x, (∏ f, A f x) * mono c b x s) = _
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv e
  intro u
  simpa using hd u s

end
section

variable {Z : ℝ → Prop}
variable {V F T : Type} {I : F → Finset V} {Q m R : ℕ}
  (D : Scheme I T Q m R) (j : Fin Q)

variable [DecidableEq V] (A : F → (V → Bool) → ℝ)
variable [Fintype F] [DecidableEq F] [Fintype V] [Fintype T] [DecidableEq T]

theorem productsZ (hm : 0 < m) {M q t : ℕ} (hM : Fintype.card (Occ I) * R ≤ M)
    (hQ : M < Q*(q+1)) (ht : ∀ j g, 2^(vol (D.part j) g) ≤ t)
    (ha : ∀ f x y, (∀ v ∈ I f, x v = y v) → A f x = A f y)
    (c b : V → ℝ) (hz : Z 0) (hr : ∀ x, Z (slope b x)) :
    ∃ a d : Fin (count I T Q m M q) → Fin m → Fin t → ℝ,
      (∀ i g l, Z (d i g l)) ∧ weighted V F A c b = SPS (count I T Q m M q) m t a d := by
  obtain ⟨k, hk⟩ := recover (low (Occ I) m q) (target D A) (fun j => term D j A) hQ
    (fun j x => target_sum D j A x)
    (fun j e x => (term_degree D j A e x).trans hM)
    (fun j e x he => term_high D j A q e x he)
  let U := Fin Q × ↥(low (Occ I) m q) × Fin (M+1) × (Fin m → T)
  let p (u : U) := D.part u.1
  let g₀ : Fin m := ⟨0,hm⟩
  let L (u : U) (g : Fin m) (x : V → Bool) :=
    if D.tag x = u.2.2.2 g then
      localEval D u.1 A u.2.1 g₀ u.2.2.1.val (k u.1 u.2.1 u.2.2.1) u.2.2.2 g x else 0
  have h (x : V → Bool) : (∏ f, A f x) = ∑ u, ∏ g, L u g (restrict (p u) g x) := by
    rw [← target_eval D A x (fun f y => ha f y x), hk]
    simp only [U, Fintype.sum_prod_type, p, L]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    rw [term_eval D j A e g₀]
    exact profile_product (lookup D j x)
      (fun w g => localEval D j A e g₀ i.val (k j e i) w g (restrict (D.part j) g x))
  have hu : Fintype.card U = count I T Q m M q := by simp [U, count, mul_assoc]
  rw [← hu]
  exact assembleZ p A L h (fun u => ht u.1) c b hz hr

end
theorem booleanZ (p C : ℕ) : ∃ m J n₀ : ℕ, 0 < m ∧
    ∀ N ≥ n₀, ∀ (V F : Type) [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
      (I : F → Finset V) (A : F → (V → Bool) → ℝ),
      SparseIncidence N C J V F I A →
      ∀ (c b : V → ℝ) (Z : ℝ → Prop), Z 0 → (∀ x, Z (slope b x)) →
        ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ (k*4^m*t)^p ≤ 2^N ∧
          ∃ a d : Fin k → Fin m → Fin t → ℝ,
            (∀ i j l, Z (d i j l)) ∧ weighted V F A c b = SPS k m t a d := by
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
  intro N hn V F _ _ _ _ I A hi c a Z hz₀ ha₀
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
  · exact productsZ H A hm hM hQ ht hi.depends c a hz₀ ha₀

end Thirteen.Contraction
