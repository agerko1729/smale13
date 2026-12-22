module

public import Thirteen.OneEven.Frame
public import Thirteen.OneEven.Texture

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (localTime local_cont Site sign)
open scoped BigOperators

variable {m n : ℕ} (K : Wells.Board m n) (i : Site n)

def delta (m : ℕ) (j : Site n) (s : Bool) (t : ℝ) := slot m j (arg s t)-slot m j (-arg s t)
theorem delta_cont (m : ℕ) (j : Site n) (s : Bool) : Continuous (delta m j s) :=
  ((slot_sm m j).continuous.comp (arg_sm s).continuous).sub
    ((slot_sm m j).continuous.comp (arg_sm s).continuous.neg)
@[simp] theorem delta_self (m : ℕ) (i : Site n) : delta m i i.1 (center i) = 1 := by
  change slot m i (mark i)-slot m i (-mark i) = 1
  simp

theorem body_shrinks (c : ℝ) :
    Continuous (fun u : Param × ℝ => (plate m n).body i.1 u.1.2
      (localTime (center i) c u) / rho m u.1.1) := by
  let t := localTime (center i) c
  have ht : Continuous t := local_cont _ _
  have h₁ : Continuous (fun u : Param × ℝ => (plate m n).margin i.1 u.1.2 (t u)) := by
    have h := ((plate m n).smooth i.1).continuous.comp ht
    have h' := (bias_sm i.1 (totalScale m n)).continuous.comp (continuous_fst.snd.prodMk ht)
    unfold Panel.margin
    exact continuous_const.add (((continuous_const.sub ht).mul (continuous_const.add h)).mul h')
  have h₂ : Continuous (fun u => (1-wave m n (arg i.1 (t u))) / rho m u.1.1) := wave_small i c
  have h₃ : Continuous (fun u => ((t u-1)*((1-wave m n (arg i.1 (t u)))/rho m u.1.1))*
      (plate m n).margin i.1 u.1.2 (t u)) := ((ht.sub continuous_const).mul h₂).mul h₁
  convert h₃ using 1
  funext u
  rw [Panel.factor]
  change (t u-1)*(1-wave m n (arg i.1 (t u)))*(plate m n).margin i.1 u.1.2 (t u)/rho m u.1.1 = _
  ring

def layer (s : Bool) (j : Site n) (h t : ℝ) := delta m j s t * token K j h t
theorem formula_eq (s : Bool) (q : Param) (t : ℝ) :
    formula K s q t = (plate m n).body s q.2 t - ∑ j : Site n, layer K s j q.1 t := by
  simp only [formula,layers,layer,delta,arg_flip,sub_mul,Finset.sum_sub_distrib]
  ring

theorem layer_shrinks {j : Site n} (h : j ≠ i) (c : ℝ) :
    Continuous (fun u : Param × ℝ => layer K i.1 j u.1.1 (localTime (center i) c u) / rho m u.1.1) := by
  have hs : Small m (center i) (delta m j i.1) := (slot_side_small i h).sub (slot_neg_small i j)
  have ht : Continuous (fun u : Param × ℝ => token K j u.1.1 (localTime (center i) c u)) :=
    (token_sm K j).continuous.comp (continuous_fst.fst.prodMk (local_cont _ _))
  simp only [layer,mul_div_right_comm]
  exact (hs c).mul ht

def errorTerm (g : Letter) (z : Param × ℝ) :=
  let h := z.1.1
  let t := localTime (center i) g.c z
  (plate m n).body i.1 z.1.2 t / rho m h -
    (∑ j ∈ Finset.univ.erase i, layer K i.1 j h t / rho m h) +
    (1-delta m i i.1 t)*g.Q.eval z.2

theorem error_cont (g : Letter) :
    Continuous (errorTerm K i g) := by
  have h := local_cont (center i) g.c
  unfold errorTerm
  apply Continuous.add
  · apply Continuous.sub (body_shrinks i g.c)
    apply continuous_finsetSum
    exact fun j hj => layer_shrinks K i (Finset.mem_erase.mp hj).1 g.c
  · exact (continuous_const.sub ((delta_cont m i i.1).comp h)).mul
      (g.Q.continuous.comp continuous_snd)

variable {y : Knobs}

theorem error_zero (g : Letter) (v : ℝ) :
    errorTerm K i g ((0,y),v) = 0 := by
  simp [errorTerm,localTime,rho]

theorem error_exact (g : Letter) (hg : K.entry i = some g)
    (q : Param) (hq : 0 < q.1) (v : ℝ) :
    formula K i.1 q (center i-g.c*q.1*v) / rho m q.1 + g.Q.eval v =
      errorTerm K i g (q,v) := by
  let t := center i-g.c*q.1*v
  have harg : (center i-t)/(g.c*q.1) = v := by
    have hc := g.hc.ne'
    unfold t
    field_simp
    ring
  have hi : layer K i.1 i q.1 t = delta m i i.1 t * (rho m q.1*g.Q.eval v) := by
    rw [layer,token,hg,Wells.kernel_value g (K.degree i g hg) _ _ hq.ne',harg]
  change formula K i.1 q t / rho m q.1 + g.Q.eval v =
    (plate m n).body i.1 q.2 t / rho m q.1 -
      (∑ j ∈ Finset.univ.erase i, layer K i.1 j q.1 t / rho m q.1) +
      (1-delta m i i.1 t)*g.Q.eval v
  rw [formula_eq,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hi,← Finset.sum_div]
  have hn := (rho_pos m hq).ne'
  field_simp
  ring

theorem core_est (g : Letter) (hg : K.entry i = some g)
    {q : ℕ → Param} (hq : Path atTop q y) (V e : ℝ) (he : 0 < e) :
    ∀ᶠ j in atTop, ∀ v ∈ Icc (-V) V,
      |(family K i.1).p (q j) (center i-g.c*(q j).1*v) / rho m (q j).1 + g.Q.eval v| < e := by
  have h : ∀ᶠ z : Param in 𝓝 (0,y), ∀ v ∈ Icc (-V) V, |errorTerm K i g (z,v)| < e := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (error_cont K i g).abs.continuousAt.eventually_lt continuousAt_const (by simp [error_zero,he])
  filter_upwards [hq.lim.eventually h,hq.pos] with j hj hp v hv
  change |formula K i.1 _ _ / _ + _| < _
  rw [error_exact K i g hg _ hp]
  exact hj v hv

end Thirteen.Classic.OneEven
