module

public import Thirteen.Factory.Shrink

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {m n D : ℕ} (K : Board m n)

def errorTerm (D : ℕ) (i : Site n) (g : Letter) (z : Param × ℝ) :=
  let h := z.1.1
  let t := localTime (center i.2) g.c z
  bare m n (sign i.1) z.1.2 t / rho m h -
    (∑ j ∈ Finset.univ.erase i, layer K i.1 j h t / rho m h) +
    h * surplus D m n i.1 t + (1-weight m i i.1 t)*g.Q.eval z.2

theorem error_cont (hD : 6 ≤ D) (i : Site n) (g : Letter) :
    Continuous (errorTerm K D i g) := by
  have h := local_cont (center i.2) g.c
  unfold errorTerm
  apply Continuous.add
  · apply Continuous.add
    · apply Continuous.sub (shrink_bare m i g.c)
      apply continuous_finsetSum
      exact fun j hj => shrink_layer K (Finset.mem_erase.mp hj).1 g.c
    · exact continuous_fst.fst.mul ((surplus_smooth D m n i.1 hD).continuous.comp h)
  · exact (continuous_const.sub ((weight_smooth m i i.1).continuous.comp h)).mul
      (g.Q.continuous.comp continuous_snd)

theorem error_zero (D : ℕ) (i : Site n) (g : Letter) (v : ℝ) :
    errorTerm K D i g ((0,0),v) = 0 := by
  simp [errorTerm,localTime,rho]

theorem error_exact (D : ℕ) (i : Site n) (g : Letter) (hg : K.entry i = some g)
    (q : Param) (hq : 0 < q.1) (v : ℝ) :
    formula K D i.1 q (center i.2-g.c*q.1*v) / rho m q.1 + g.Q.eval v =
      errorTerm K D i g (q,v) := by
  let t := center i.2-g.c*q.1*v
  have harg : (center i.2-t)/(g.c*q.1) = v := by
    have hc := g.hc.ne'
    unfold t
    field_simp
    ring
  have hi : layer K i.1 i q.1 t = weight m i i.1 t * (rho m q.1*g.Q.eval v) := by
    rw [layer,hg,kernel_value g (K.degree i g hg) _ _ hq.ne',harg]
  change formula K D i.1 q t / rho m q.1 + g.Q.eval v =
    bare m n (sign i.1) q.2 t / rho m q.1 -
      (∑ j ∈ Finset.univ.erase i, layer K i.1 j q.1 t / rho m q.1) +
      q.1 * surplus D m n i.1 t + (1-weight m i i.1 t)*g.Q.eval v
  rw [formula,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hi,← Finset.sum_div]
  have hn := (rho_pos m hq).ne'
  field_simp
  ring

theorem core (hD : 6 ≤ D) (i : Site n) (g : Letter) (hg : K.entry i = some g)
    {q : ℕ → Param} (hq : Path atTop q (0,0)) (V e : ℝ) (he : 0 < e) :
    ∀ᶠ j in atTop, ∀ v ∈ Icc (-V) V,
      |(family K D hD i.1).p (q j) (center i.2-g.c*(q j).1*v) / rho m (q j).1 + g.Q.eval v| < e := by
  have h : ∀ᶠ z : Param in 𝓝 (0,0), ∀ v ∈ Icc (-V) V, |errorTerm K D i g (z,v)| < e := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (error_cont K hD i g).abs.continuousAt.eventually_lt continuousAt_const (by simp [error_zero,he])
  filter_upwards [hq.lim.eventually h,hq.pos] with j hj hp v hv
  change |formula K D i.1 _ _ / _ + _| < _
  rw [error_exact K D i g hg _ hp]
  exact hj v hv

end Wells

end Thirteen.Classic.Tuning
