module

public import Sextic.Journey

@[expose] public section

/-! Changing the energy coordinate to ordinate on the bottom section. -/

noncomputable section
open Set Filter Topology Hilbert16
namespace Sextic.Degree

def bottomLabel (m : ℕ) (R y : ℝ) : ℝ := m+y+y^2/(4*R)

theorem bottomLabel_smooth (m : ℕ) (R : ℝ) : ContDiff ℝ ⊤ (bottomLabel m R) :=
  (contDiff_const.add contDiff_id).add ((contDiff_id.pow 2).div_const _)

theorem bottomLabel_ordinate {m : ℕ} {R s : ℝ} (hR : (m:ℝ) < R) (hs : 0 < s) :
    bottomLabel m R (ordinate m R s) = s := by
  have hR' : 0 < R := (Nat.cast_nonneg m).trans_lt hR
  have h := Real.sq_sqrt (show 0 ≤ R*(R+s-m) from mul_nonneg hR'.le (by linarith))
  unfold bottomLabel ordinate
  generalize Real.sqrt (R*(R+s-m)) = z at h ⊢
  field_simp
  nlinarith

theorem ordinate_bottomLabel {m : ℕ} {R y : ℝ} (hR : (m:ℝ) < R) (hy : y < -2*R) :
    ordinate m R (bottomLabel m R y) = y := by
  have hR' : 0 < R := (Nat.cast_nonneg m).trans_lt hR
  have he : R*(R+bottomLabel m R y-m) = (R+y/2)^2 := by
    unfold bottomLabel
    field_simp
    ring
  rw [ordinate,he,Real.sqrt_sq_eq_abs,abs_of_neg (by linarith)]
  ring

theorem section_bottom {g : ℝ → ℝ} {A : Data} {m : ℕ} {s : ℝ} (hg : g 0 = m)
    (hm : (m:ℝ) < A.R) (hs : 0 < s) : Section g A s 0 (bottom m A.R) := by
  have hR : 0 < A.R := (Nat.cast_nonneg m).trans_lt hm
  refine ⟨?_, .of_forall fun _ => rfl, ?_, ?_, Or.inr ⟨rfl,rfl⟩⟩
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact ordinate_contDiffAt hm hs
  · filter_upwards [lt_mem_nhds hs] with t ht
    change g 0 + ordinate m A.R t + (ordinate m A.R t)^2/(4*A.R) = t
    rw [hg]
    exact bottomLabel_ordinate hm ht
  · change 1 + ordinate m A.R s / (2*A.R) ≠ 0
    have h : ordinate m A.R s / (2*A.R) < -1 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith [ordinate_below hm hs])
    linarith

def canonical (A : Data) : Transition := fun p =>
  returnMap (approxField (Passage.perturbed A p.1.1 p.1.2) 2 0) (-2*A.R) p.2

theorem perturbed_regular {A : Data} (ha : A.regular) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    (Passage.perturbed A r ε).regular := ⟨pow_pos hr _,ha.2⟩

private theorem bottom_transverse {A : Data} (ha : A.regular) (hS : A.S.eval 0 = 0)
    {r : ℝ} (hr : r < -2*A.R) : rational A (point r) 0 ≠ 0 := by
  intro h
  have hneg := bottom_section_neg ha hS hr
  change velocity (clearedField A) (point r) 0 < 0 at hneg
  rw [cleared_velocity ha, Pi.smul_apply, h, smul_zero] at hneg
  exact lt_irrefl _ hneg

open Transition

private def chart (f : ℝ → ℝ) : Transition := fun p => f p.2

private theorem chart_regular {g : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ ⊤ g s) :
    Regular (chart g) s := regular_of_smooth (h.comp (f := Prod.snd) (base s) contDiffAt_snd)

private theorem jet_change {M : Transition} {x y f : ℝ} (h : Jet M x f)
    {g k : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g y) (hk : ContDiffAt ℝ ⊤ k x)
    (hgy : g y = x) (hkg : ∀ᶠ t in 𝓝 y, k (g t) = t) :
    Jet (Transition.comp (chart k) (Transition.comp M (chart g))) y (deriv k x * f) := by
  have hG := chart_regular hg
  have hM : Regular M (chart g (base y)) := by
    change Regular M (g y)
    rw [hgy]
    exact h.1
  have hgM : Transition.comp M (chart g) (base y) = x := by
    change M (base (g y)) = x
    rw [hgy,h.value]
  have hK : Regular (chart k) (Transition.comp M (chart g) (base y)) := by
    rw [hgM]
    exact chart_regular hk
  refine ⟨(hG.comp hM).comp hK,?_,?_⟩
  · have ht : Tendsto g (𝓝 y) (𝓝 x) := hgy ▸ hg.continuousAt.tendsto
    filter_upwards [ht.eventually h.2.1,hkg] with r hr he
    change k (M (base (g r))) = r
    rw [hr,he]
  rw [(hG.comp hM).hcomp hK,hgM,hG.hcomp hM]
  rw [horizontal_eq ((chart_regular hk).2.differentiableAt (by simp)),
    horizontal_eq (hG.2.differentiableAt (by simp))]
  change deriv (fun _ : ℝ => k x) 0 + deriv k x *
    (Sextic.horizontal (zeroWidth M) (0,g y) +
      Sextic.vertical (zeroWidth M) (0,g y) * deriv (fun _ : ℝ => g y) 0) = _
  simp [hgy,h.2.2]

theorem bottom_return {A : Data} (ha : A.regular) (hS : A.S.eval 0 = 0)
    {m : ℕ} (hm : (m:ℝ) < A.R) {s f : ℝ} (hs : 0 < s)
    (h : Journey A s f (bottom m A.R) (bottom m A.R)) :
    LocalReturn A (canonical A) (ordinate m A.R s) (deriv (ordinate m A.R) s * f) := by
  obtain ⟨M,hM,harc⟩ := h
  let g := bottomLabel m A.R
  let k := ordinate m A.R
  let y := k s
  have hbelow := ordinate_below hm hs
  have hg := (bottomLabel_smooth m A.R).contDiffAt (x := y)
  have hk := ordinate_contDiffAt hm hs
  have hgy : g y = s := bottomLabel_ordinate hm hs
  have hkg : ∀ᶠ t in 𝓝 y, k (g t) = t :=
    (gt_mem_nhds hbelow).mono fun t ht => ordinate_bottomLabel hm ht
  let G := Transition.advance (chart g)
  let N := Transition.comp (chart k) (Transition.comp M (chart g))
  have hG : Tendsto G (𝓝 (base y)) (𝓝 (base s)) := by
    have he : G (base y) = base s := by change base (g y) = base s; rw [hgy]
    rw [← he]
    exact (continuousAt_fst.prodMk (chart_regular hg).1.self_of_nhds.1).tendsto
  have hN : N.Jet y (deriv k s * f) := jet_change hM hg hk hgy hkg
  refine ⟨N,hN,?_⟩
  have hy₀ : N (base y) < -2*A.R := by rw [hN.value]; exact hbelow
  have h₁ : ∀ᶠ p in 𝓝 (base y), p.2 < -2*A.R := continuousAt_snd.eventually (gt_mem_nhds hbelow)
  filter_upwards [hG.eventually harc,h₁,hN.1.1.self_of_nhds.1.eventually (gt_mem_nhds hy₀)]
    with p hleg hr hs' hw
  let a := Passage.perturbed A p.1.1 p.1.2
  have ha' : a.regular := perturbed_regular ha hw _
  have hleg' : Leg a (-2*A.R) (point p.2) (point (N p)) := by
    have hu := hleg hw
    change Leg a (-2*A.R) (point (k (g p.2))) (point (N p)) at hu
    rwa [show k (g p.2) = p.2 from ordinate_bottomLabel hm hr] at hu
  obtain ⟨T,z,hz⟩ := hleg'.hit hr hs' (bottom_transverse ha' hS hr) (bottom_transverse ha' hS hs')
  obtain ⟨_,_,hc⟩ := hz.cleared ha' 2
  have he : canonical A p = N p := returnMap_eq hc.toHit
  exact ⟨he,T,z,he.symm ▸ hz⟩

end Sextic.Degree
