module

public import Sextic.FirstVariation

@[expose] public section

/-! Scalar transition families. The parameters are the width coordinate,
the perturbation, and the incoming label, in that order. -/
noncomputable section
open Set Filter Topology
namespace Sextic
abbrev Params := (ℝ × ℝ) × ℝ
abbrev Transition := Params → ℝ
namespace Transition
variable {F G : Transition} {x : ℝ} {p : Params}
def base (x : ℝ) : Params := ((0,0),x)
def zeroWidth (F : Transition) (p : ℝ × ℝ) := F ((0,p.1),p.2)

def stable (F : Transition) (p : Params) : Prop :=
  ContinuousAt F p ∧ DifferentiableAt ℝ (fun r => F (p.1,r)) p.2 ∧
    ContinuousAt (vertical F) p

def Regular (F : Transition) (x : ℝ) : Prop :=
  (∀ᶠ p in 𝓝 (base x), stable F p) ∧ ContDiffAt ℝ ⊤ (zeroWidth F) (0,x)

lemma stable_of_smooth (h : ContDiffAt ℝ ⊤ F p) : stable F p :=
  ⟨h.continuousAt, (h.differentiableAt (by simp)).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id),
    (vertical_contDiffAt h).continuousAt⟩

lemma regular_of_smooth (h : ContDiffAt ℝ ⊤ F (base x)) : Regular F x :=
  ⟨(h.eventually (by simp)).mono (fun _ ht => stable_of_smooth ht),
    ContDiffAt.comp (f := fun q : ℝ × ℝ => (((0:ℝ),q.1),q.2)) _ h
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)⟩

def advance (F : Transition) (p : Params) : Params := (p.1,F p)
def comp (G F : Transition) : Transition := G ∘ advance F

lemma vertical_comp (hf : stable F p) (hg : stable G (advance F p)) :
    vertical (comp G F) p = vertical G (advance F p) * vertical F p := by
  have hd : DifferentiableAt ℝ (fun r => G (p.1,r)) (F (p.1,p.2)) := hg.2.1
  have he := hd.hasDerivAt.comp p.2 hf.2.1.hasDerivAt
  exact he.deriv

lemma Regular.comp (hf : Regular F x) (hg : Regular G (F (base x))) :
    Regular (Transition.comp G F) x := by
  have ha : ContinuousAt (advance F) (base x) := continuousAt_fst.prodMk hf.1.self_of_nhds.1
  have he := hf.1.and (ha.tendsto.eventually hg.1)
  constructor
  · filter_upwards [he,eventually_eventually_nhds.mpr he] with q hq hh
    have hq' : ContinuousAt (advance F) q := continuousAt_fst.prodMk hq.1.1
    have hz : DifferentiableAt ℝ (fun r => G (q.1,r)) (F (q.1,q.2)) := hq.2.2.1
    have hd := hz.comp q.2 hq.1.2.1
    refine ⟨hq.2.1.comp hq',hd,?_⟩
    have eq' : vertical (Transition.comp G F) =ᶠ[𝓝 q]
        fun z => vertical G (advance F z) * vertical F z := hh.mono fun _ h => vertical_comp h.1 h.2
    exact ((hq.2.2.2.comp hq').mul hq.1.2.2).congr_of_eventuallyEq eq'
  exact ContDiffAt.comp (f := fun p => (p.1,zeroWidth F p)) (0,x) hg.2 (contDiffAt_fst.prodMk hf.2)

lemma Regular.hcomp (hf : Regular F x) (hg : Regular G (F (base x))) :
    horizontal (zeroWidth (Transition.comp G F)) (0,x) =
      horizontal (zeroWidth G) (0,F (base x)) +
        vertical (zeroWidth G) (0,F (base x)) * horizontal (zeroWidth F) (0,x) := by
  let f := zeroWidth F
  let g := zeroWidth G
  have hd := hf.2.differentiableAt (by simp)
  have he := hg.2.differentiableAt (by simp)
  have hz₀ := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
  have hz : HasDerivAt (fun t => (t,f (t,x))) (1,horizontal f (0,x)) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk hz₀
  rw [horizontal_eq ((hf.comp hg).2.differentiableAt (by simp)), vertical_eq he]
  have ha := (he.hasFDerivAt.comp_hasDerivAt (0:ℝ) hz).deriv
  change deriv (fun t => g (t,f (t,x))) 0 = _ at ha
  change deriv (fun t => g (t,f (t,x))) 0 = _
  rw [ha, show ((1,horizontal f (0,x)):ℝ×ℝ) = (1,0)+horizontal f (0,x) • (0,1) by ext <;> simp,
    map_add,map_smul,smul_eq_mul,mul_comm]
  rfl

def Jet (F : Transition) (x f : ℝ) : Prop :=
  Regular F x ∧ (∀ᶠ t in 𝓝 x, F (base t) = t) ∧ horizontal (zeroWidth F) (0,x) = f

lemma Jet.value {f : ℝ} (hf : Jet F x f) : F (base x) = x := hf.2.1.self_of_nhds
lemma Jet.deriv {f : ℝ} (hf : Jet F x f) : vertical F (base x) = 1 :=
  (Filter.EventuallyEq.deriv_eq hf.2.1).trans (hasDerivAt_id' x).deriv

lemma Jet.comp {f g : ℝ} (hf : Jet F x f) (hg : Jet G x g) :
    Jet (Transition.comp G F) x (f+g) := by
  have hg' : Regular G (F (base x)) := hf.value.symm ▸ hg.1
  refine ⟨hf.1.comp hg',?_,?_⟩
  · filter_upwards [hf.2.1,hg.2.1] with r h₁ h₂
    change G (base (F (base r))) = r
    rw [h₁,h₂]
  rw [hf.1.hcomp hg',hf.value,hf.2.2,hg.2.2,show vertical (zeroWidth G) (0,x) = 1 from hg.deriv]
  ring
end Transition
end Sextic
