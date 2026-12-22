module

public import Thirteen.Nest.Signals

@[expose] public section

noncomputable section
namespace Thirteen.Classic
open Set Filter Topology Hilbert16 Sextic Sextic.Degree
open scoped NNReal

theorem dilated_hit {f g : Polynomial ℝ} {w r s T : ℝ} {z : ℝ → Plane}
    (hw : 0 < w) (hg : ∀ u, g.eval (w*u) = w*f.eval u)
    (h : StrictHit (classicalField f) 0 r s T z) :
    StrictHit (classicalField g) 0 (w*r) (w*s) T (fun t => w • z t) := by
  have he (a : ℝ) : w • point a = point (w*a) := by
    funext i
    fin_cases i <;> simp [point]
  have hv (x : Plane) : velocity (classicalField g) (w • x) = w • velocity (classicalField f) x := by
    simp only [field_eval]
    funext i
    fin_cases i <;> simp [rhs,hg,mul_sub]
  have hc (t : ℝ) (ht : t ∈ Ioo 0 T) : (w • z t) 0 ≠ 0 ∨ 0 < (w • z t) 1 := by
    rcases h.clearance t ht with hn | hp
    · exact Or.inl (mul_ne_zero hw.ne' hn)
    · exact Or.inr (mul_pos hw hp)
  refine ⟨⟨mul_neg_of_pos_of_neg hw h.incoming,mul_neg_of_pos_of_neg hw h.outgoing,?_,
    h.positive,?_,?_,?_,?_⟩,?_,hc⟩
  · rw [← he,hv]
    exact mul_ne_zero hw.ne' h.transverse
  · rw [h.start,he]
  · rw [h.finish,he]
  · intro t ht
    rw [hv]
    exact (h.ode t ht).const_smul w
  · intro t ht u hu hx
    rcases hc t ht with h' | h'
    · exact h' (congrFun hx 0)
    · change w • z t = point u at hx
      rw [hx] at h'
      exact (not_lt_of_ge hu.le) h'
  · rw [← he,hv]
    exact mul_ne_zero hw.ne' h.finalTransverse

theorem Signals.dilate {f g : Polynomial ℝ} {R : ℕ} {a b w : ℝ}
    {x : Fin (R+1) → ℝ} (h : Signals f a b x) (hw : 0 < w)
    (hg : ∀ u, g.eval (w*u) = w*f.eval u) :
    Signals g (w*a) (w*b) (fun i => w*x i) := by
  have hp {y : ℝ} (hy : y ∈ Icc a b) :
      returnMap (classicalField g) 0 (w*y) = w*returnMap (classicalField f) 0 y := by
    obtain ⟨s,T,z,hh⟩ := h.hits y hy
    rw [returnMap_eq (dilated_hit hw hg hh).toHit, returnMap_eq hh.toHit]
  have cover {r : ℝ} (hr : r ∈ Icc (w*a) (w*b)) : ∃ y ∈ Icc a b, w*y = r := by
    refine ⟨r/w,⟨(le_div_iff₀ hw).mpr ?_,(div_le_iff₀ hw).mpr ?_⟩,?_⟩
    · rw [mul_comm]; exact hr.1
    · rw [mul_comm]; exact hr.2
    · field_simp
  refine ⟨?_,?_,fun _ _ h' => mul_lt_mul_of_pos_left (h.ordered h') hw,
    fun i => ⟨mul_le_mul_of_nonneg_left (h.interval i).1 hw.le,
      mul_le_mul_of_nonneg_left (h.interval i).2 hw.le⟩,?_⟩
  · intro r hr
    obtain ⟨y,hy,rfl⟩ := cover hr
    obtain ⟨s,T,z,hh⟩ := h.hits y hy
    exact ⟨_,_,_,dilated_hit hw hg hh⟩
  · intro r hr s hs hrs
    obtain ⟨u,hu,rfl⟩ := cover hr
    obtain ⟨v,hv,rfl⟩ := cover hs
    rw [hp hu,hp hv]
    exact mul_le_mul_of_nonneg_left (h.monotone hu hv ((mul_le_mul_iff_right₀ hw).mp hrs)) hw.le
  · intro i
    dsimp only
    rw [hp (h.interval _),hp (h.interval _),← mul_sub,← mul_sub,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos hw hw) (h.signs i)


end Thirteen.Classic
