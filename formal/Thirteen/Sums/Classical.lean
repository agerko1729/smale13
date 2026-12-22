module

public import Thirteen.Sums.Large
public import Thirteen.Lie.Main
public import Thirteen.Tuning.Main
public import Thirteen.Classic.Count

@[expose] public section

noncomputable section
namespace Thirteen.Classic

theorem built_paired {d Q r L R : ℕ} {f : ℝ → ℝ} (ho : Odd d)
    (hcost : 100*(Q+3)*(L+1) ≤ d) (hf : Sums.Built Q r L f)
    (X : Fin (R+1) → ℝ) (hX : StrictMono X) (hAlt : Alternates (fun i => f (X i))) :
    ∃ F : Polynomial ℝ, ∃ μ : ℝ, 0 < μ ∧ F.natDegree = d ∧ 0 < F.leadingCoeff ∧ Paired F μ R := by
  obtain ⟨U,V,hU,hV,hUd,hVd,A,B,hA,hB,ha⟩ := realize_positive hf X hAlt
  let Z := fun i => Real.exp (X i)
  have hz : StrictMono Z := fun _ _ h => Real.exp_lt_exp.mpr (hX h)
  exact realize_two_words ho hcost U V hU hV hUd hVd
    Z A B hz (Real.exp_pos _) hA hB ha

/-- The monic classical equation defeats every fixed polynomial bound
at every sufficiently large odd degree. -/
theorem superpolynomial (C p : ℕ) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d ≥ d₀, Odd d → ∃ R : ℕ, C*d^p < R ∧ ManyCycles d R := by
  obtain ⟨d₀,h₀⟩ := Sums.built_superpoly C p
  refine ⟨d₀+2,by omega,?_⟩
  intro d hd ho
  obtain ⟨Q,r,L,R,hcost,hR,f,X,hf,hX,hAlt⟩ := h₀ d (by omega)
  obtain ⟨F,μ,hμ,hdeg,hcoeff,hp⟩ := built_paired ho hcost hf X hX hAlt
  exact ⟨R,hR,paired_many hdeg hcoeff (by omega) ho hμ hp⟩

theorem negative_answer : NegativeAnswer := by
  intro A q
  obtain ⟨C,hC⟩ := exists_nat_gt A
  obtain ⟨p,hp⟩ := exists_nat_gt q
  obtain ⟨d₀,hd₀,hs⟩ := superpolynomial C p
  refine ⟨d₀,by omega,?_⟩
  intro d hd ho
  obtain ⟨N,hN,hf⟩ := hs d hd ho
  refine ⟨N,?_,hf⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have he : (d : ℝ)^q ≤ (d : ℝ)^p := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hd' hp.le
  exact (mul_le_mul hC.le he (by positivity) (by positivity)).trans_lt (by exact_mod_cast hN)

#print axioms negative_answer
end Thirteen.Classic
