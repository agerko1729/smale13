module

public import Thirteen.OneEven.UpperRep

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

def dipD (n : ℕ) := 5+(n^2+1)*4
def blendD (n : ℕ) := dipD (n^12)+dipD n
def bodyD (m n : ℕ) := (2+restD m n)+(4+2*restD m n+blendD (totalScale m n))
def sizeD (m n : ℕ) := bodyD m n+(slotD m n+2*m)

theorem dipRep (s : Bool) (n : ℕ) : Rep (dipD n) (fun r t => sign r*dip s n t) := by
  have h := (Rep.point.divc (z (well s))).mul ((Rep.time.sub (Rep.const (well s) 2)).bell n)
  simp only [arg,mul_div_assoc,mul_assoc] at h
  exact h

theorem blendRep (s : Bool) (n : ℕ) (x : ℝ) :
    Rep (blendD n) (fun r t => sign r*blend s n x t) := by
  have h₁ := ((dipRep s (n^12)).cmul (width s x)).mono (e := blendD n) (by unfold blendD; omega)
  have h₂ := ((dipRep s n).cmul (1-width s x)).mono (e := blendD n) (by unfold blendD; omega)
  convert h₁.add h₂ using 1
  funext r t
  unfold blend
  ring

theorem biasRep (n : ℕ) (y : Knobs) : Rep (blendD n) (fun s t => bias s n y t) := by
  have h (r : Bool) := (blendRep r n y.2).cmul (height r y.1)
  convert (h true).sub (h false) using 1
  funext s t
  cases s <;> simp [bias,sub_eq_add_neg,add_comm]

theorem bodyRep (m n : ℕ) (y : Knobs) :
    Rep (bodyD m n) (fun s t => (plate m n).body s y t) := by
  let P := plate m n
  have hb : Rep (2+restD m n) P.base :=
    (Rep.time.sub (Rep.const 1 2)).mul ((Rep.const 1 _).sub (waveRep m n))
  have hc : Rep (4+2*restD m n) P.mask :=
    (((Rep.const 1 2).sub Rep.time).pow 2).mul ((Rep.const 1 _).sub ((waveRep m n).pow 2))
  exact hb.sub' (hc.mul (biasRep (totalScale m n) y))

theorem formulaRep {m n : ℕ} (K : Wells.Board m n) (q : Param) :
    Rep (sizeD m n) (fun s t => formula K s q t) := by
  have h := layersRep K q.1
  have hh := (bodyRep m n q.2).sub' (h.sub h.flip)
  have he : (fun s t => formula K s q t) =
      (fun s t => (plate m n).body s q.2 t - (layers K s q.1 t - layers K (!s) q.1 t)) := by
    funext s t
    unfold formula
    ring
  rw [he]
  exact hh

theorem polynomial {m n D : ℕ} (K : Wells.Board m n) (hD : sizeD m n < D) (q : Param) :
    ∃ F : Polynomial ℝ, F.natDegree < D ∧ F.coeff 1 = 0 ∧
      (∀ x, F.eval x + F.eval (-x) = 2*F.eval 0+x^2) ∧
      ∀ t, 0 ≤ t → profile F 1 t = formula K true q t ∧ profile F (-1) t = formula K false q t := by
  obtain ⟨F,hdeg,h⟩ := formulaRep K q
  have he (x : ℝ) (hx : 0 ≤ x) : F.eval x + F.eval (-x) = x^2-2 := by
    have hh := formula_sum K true q (x^2/2)
    simp only [Bool.not_true] at hh
    have h₁ := h true (x^2/2) (by positivity)
    have h₂ := h false (x^2/2) (by positivity)
    simp only [Wells.sign_true,Wells.sign_false,profile,one_mul,neg_one_mul,
      show 2*(x^2/2) = x^2 by ring,Real.sqrt_sq hx] at h₁ h₂
    linarith
  have he₀ := he 0 le_rfl
  norm_num at he₀
  refine ⟨F,hdeg.trans_lt hD,profile_flat ((family K true).pc q |>.differentiable (by norm_num) 0)
    (h true),?_,fun t ht => ⟨h true t ht,h false t ht⟩⟩
  intro x
  rcases le_total 0 x with hx | hx
  · linarith [he x hx]
  · have h' := he (-x) (neg_nonneg.mpr hx)
    rw [neg_neg,neg_sq] at h'
    linarith

end Thirteen.Classic.OneEven
