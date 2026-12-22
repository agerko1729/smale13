module

public import ArticleStatement
public import Thirteen.Questions

/-!
Consequences of Theorem 1.1. This module imports only the statements,
so these implications do not depend on how the examples are constructed.
-/

@[expose] public section
noncomputable section
namespace Smale13.Article

/-- Eventually the exponent exceeds `q + 1`, and the extra factor
of the degree absorbs any prescribed constant. -/
private theorem rate_dominates (c A q : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, ∀ d : ℕ, k ≤ d →
      A * (d : ℝ)^q ≤ (d : ℝ)^(c * Real.sqrt (Real.log (Real.log d))) := by
  let x := (q + 1) / c
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max 1 A) (Real.exp (Real.exp (x^2))))
  refine ⟨k, fun d hd => ?_⟩
  have h := hk.le.trans (Nat.cast_le.mpr hd : (k : ℝ) ≤ d)
  obtain ⟨⟨h1, hA⟩, he⟩ := (max_le_iff.mp h).imp_left max_le_iff.mp
  have hp : 0 < (d : ℝ) := zero_lt_one.trans_le h1
  have hlog : Real.exp (x^2) ≤ Real.log d := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  have hloglog : x^2 ≤ Real.log (Real.log d) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog
  have hx : x ≤ Real.sqrt (Real.log (Real.log d)) := by
    refine (le_abs_self x).trans ?_
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hloglog
  have hq : q + 1 ≤ c * Real.sqrt (Real.log (Real.log d)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hx
  calc
    A * (d : ℝ)^q ≤ (d : ℝ) * (d : ℝ)^q :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hp.le _)
    _ = (d : ℝ)^(q + 1) := by rw [Real.rpow_add hp, Real.rpow_one, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hq

private theorem lower_lienard {d : ℕ} {a b : ℝ} {f : Polynomial ℝ}
    (hab : a ≤ b) (h : Lienard d b f) : Lienard d a f := by
  obtain ⟨hm, hd, h0, h1, hz, n, hn, hC⟩ := h
  exact ⟨hm, hd, h0, h1, hz, n, hab.trans_lt hn, hC⟩

/-- The complete conclusion for the very same three classes with any fixed
power and arbitrary prefactor in place of the displayed bound. -/
theorem exceeds_every_power (h : Statement) (A q : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      let b := A * (d : ℝ)^q
      Planar d b ∧ (∃ f, Lienard d b f) ∧
        (Odd d → ∃ f, Lienard d b f ∧
          0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0) := by
  obtain ⟨c, hc, j, hj, hr⟩ := h
  obtain ⟨k, hk⟩ := rate_dominates c A q hc
  refine ⟨max j k, hj.trans (le_max_left ..), fun d hd => ?_⟩
  have hb := hk d ((le_max_right ..).trans hd)
  obtain ⟨⟨V, hV, n, hn, hC⟩, ⟨f, hf⟩, ho⟩ := hr d ((le_max_left ..).trans hd)
  refine ⟨⟨V, hV, n, hb.trans_lt hn, hC⟩, ⟨f, lower_lienard hb hf⟩, fun hodd => ?_⟩
  obtain ⟨g, hg, he⟩ := ho hodd
  exact ⟨g, lower_lienard hb hg, he⟩

/-- Excluding all other periodic orbits that meet a neighborhood also
excludes those contained in that neighborhood. -/
private theorem isolated {F : Plane → Plane} {C : Set Plane} (h : Cycle F C) :
    Orbit F C ∧ ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧
      ∀ D, Orbit F D → D ⊆ U → D = C := by
  obtain ⟨hC, U, hu, hsub, hdis⟩ := h
  refine ⟨hC, U, hu, hsub, ?_⟩
  intro D hD hDU
  by_contra hne
  have hsep := Set.disjoint_left.mp (hdis D hD hne)
  obtain ⟨z, _, _, _, rfl⟩ := hD
  exact hsep (Set.mem_range_self 0) (hDU (Set.mem_range_self 0))

/-- The manuscript's theorem refutes both proposed bounds of Problem 13.
The second argument uses an odd degree of the form `2*k+1`. -/
theorem smale_of_statement (h : Statement) :
    ¬ Thirteen.Smale.GeneralBound ∧ ¬ Thirteen.Smale.LienardBound := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨k, _, hk⟩ := exceeds_every_power h 1 q
    obtain ⟨V, hd, n, hn, C, hi, hc, _⟩ := (hk k le_rfl).1
    have hr := hq V n C hi (fun i => isolated (hc i).1)
    rw [hd, hd, max_self] at hr
    exact not_lt_of_ge hr (by simpa using hn)
  · rintro ⟨q, hq⟩
    obtain ⟨k, _, hk⟩ := exceeds_every_power h 1 q
    obtain ⟨f, hm, hd, h0, _, _, n, hn, C, hi, hc, _⟩ := (hk (2*k+1) (by omega)).2.1
    have hr := hq k f n C hd hm h0 hi (fun i => isolated (hc i).1)
    rw [hd] at hr
    exact not_lt_of_ge hr (by simpa using hn)

#print axioms smale_of_statement

end Smale13.Article
