module

public import Thirteen.Factory.Degrees

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
variable {D m n : ℕ}

def sideWord (w₁ w₂ : List Letter) (s : Bool) := if s then w₁ else w₂

def layout (n : ℕ) (w₁ w₂ : List Letter) (dg₁ : ∀ g ∈ w₁, g.Q.natDegree ≤ m)
    (dg₂ : ∀ g ∈ w₂, g.Q.natDegree ≤ m) : Board m n where
  entry i := (sideWord w₁ w₂ i.1)[i.2.val]?
  degree i g h := by
    obtain ⟨s,i⟩ := i
    have hmem := List.mem_of_getElem? h
    cases s
    · exact dg₂ g hmem
    · exact dg₁ g hmem

private theorem small_square {p : Knobs → Prop} (hp : ∀ᶠ y in 𝓝 0, p y) :
    ∃ d, 0 < d ∧ d ≤ 1/10 ∧ ∀ y ∈ Knobs.square d, p y := by
  obtain ⟨e,he,h⟩ := Metric.eventually_nhds_iff.mp hp
  let d := min (e/2) (1/10)
  have hd : d < e := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨d,by unfold d; positivity,min_le_right _ _,fun y hy => h ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero] using
    And.intro ((abs_le.mpr hy.1).trans_lt hd) ((abs_le.mpr hy.2).trans_lt hd)

theorem produce {w₁ w₂ : List Letter} (K : Board m n) (hD : Odd D)
    (hd : 100*(m+3)*(n+1) ≤ D) (hl : 6 ≤ D)
    (hplus : Realizes (family K D hl true) m (summit m n) w₁)
    (hminus : Realizes (family K D hl false) m (summit m n) w₂) :
    Nonempty (Factory D m w₁ w₂) := by
  let p := family K D hl true
  let q := family K D hl false
  let b := summit m n
  have ep : ∀ y, p.p (0,y) = bare m n 1 y := formula_zero K D true
  have eq : ∀ y, q.p (0,y) = bare m n (-1) y := formula_zero K D false
  obtain ⟨δ,hδ,hd',hs⟩ := small_square ((shape_near ep).and (shape_near eq))
  have hb := summit_bounds m n
  have hmax : b+δ < 7/5 := by linarith [hb.2]
  have hdiff (s : Bool) (h y z r t : ℝ) :
      (family K D hl s).p (h,(z,r)) t - (family K D hl s).p (h,(y,r)) t =
        sign s * ((z-y)*tilt m n t) := by
    simp only [family,formula,bare]
    ring
  refine ⟨⟨p,q,b,δ,hδ,fun y hy => (hs y hy).1,fun y hy => (hs y hy).2,
    ?_,?_,?_,?_,?_,hplus,hminus⟩⟩
  · have hh : 0 < tilt m n 1 := tilt_pos m n (by norm_num) hb.1.ne
    refine ⟨2*tilt m n 1,by positivity,?_⟩
    intro y _
    rw [ep,eq,bare,bare,lever_one]
    ring
  · intro h _ y z hyz r t ht
    have hn := mul_nonneg (sub_nonneg.mpr hyz.le)
      (tilt_nonneg m n ⟨ht.1,ht.2.trans hmax.le⟩)
    have h₁ := hdiff true h y z r t
    have h₂ := hdiff false h y z r t
    simp only [sign_true,sign_false,one_mul,neg_one_mul] at h₁ h₂
    exact ⟨sub_nonneg.mp (h₁.symm ▸ hn),sub_nonpos.mp (h₂.symm ▸ neg_nonpos.mpr hn)⟩
  · intro h _ y z hyz r t ht
    have ht' := tilt_pos m n ⟨by linarith [hb.1,ht.1],ht.2.trans_lt hmax⟩ ht.1.ne'
    apply sub_pos.mp
    rw [hdiff,sign_true,one_mul]
    exact mul_pos (sub_pos.mpr hyz) ht'
  · obtain ⟨c,hc,hr⟩ := cross_action ep eq
    exact ⟨c,hc,fun r _ => hr r⟩
  · intro u hu
    obtain ⟨F,hF,hF',he⟩ := encode K u hu hD hd
    exact ⟨F,hF,hF',fun t ht => ⟨he true t ht,he false t ht⟩⟩
end Wells

end Thirteen.Classic.Tuning
