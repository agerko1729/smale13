module

public import Sextic.DegreeLeg
public import Sextic.Nesting.Nearest

@[expose] public section

/-! Arcs of a polynomial field avoiding the closed lower ray. A half
circuit additionally avoids the entire vertical line at intermediate times. -/
noncomputable section
open Hilbert16 Set Filter Topology
namespace Sextic.Gap

def Run (V : Field) (cut : ℝ) (x y : Plane) : Prop :=
  ∃ T > 0, ∃ z : ℝ → Plane, z 0 = x ∧ z T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (velocity V (z t)) t) ∧
    (∀ t ∈ Ioo 0 T, Degree.Away cut (z t))

theorem Run.join {V : Field} {cut : ℝ} {x y z : Plane} (h : Run V cut x y)
    (k : Run V cut y z) (hy : Degree.Away cut y) : Run V cut x z := by
  obtain ⟨T,hT,f,h₀,h₁,hf,hf'⟩ := h
  obtain ⟨S,hS,g,h₂,h₃,hg,hg'⟩ := k
  let G := fun t => g (t-T)
  let F := fun t => if t ≤ T then f t else G t
  have hTG : G T = y := by simpa [G] using h₂
  have hTF : F T = y := by simpa [F] using h₁
  have hfG (t : ℝ) (ht : t ∈ Icc T (T+S)) : HasDerivAt G (velocity V (G t)) t :=
    (hg (t-T) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t T
  refine ⟨T+S,add_pos hT hS,F,by simpa [F,hT.le] using h₀,
    by simpa [F,G,not_le.mpr (lt_add_of_pos_right T hS)] using h₃,?_,?_⟩
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · have he : F =ᶠ[𝓝 t] f := (gt_mem_nhds hl).mono fun _ hx => ite_eq_left hx.le
      rw [he.self_of_nhds]
      exact (hf t ⟨ht.1,hl.le⟩).congr_of_eventuallyEq he
    · rw [hTF]
      have he : EqOn F f (Iic t) := fun _ hx => ite_eq_left hx
      have he' : EqOn F G (Ici t) := by
        intro s hs
        change t ≤ s at hs
        rcases hs.eq_or_lt with rfl | hs
        · exact hTF.trans hTG.symm
        · exact ite_eq_right (not_le_of_gt hs)
      have l := (hf t ⟨hT.le,le_rfl⟩).hasDerivWithinAt.congr_of_mem he (le_refl t)
      have r := (hfG t ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem he' (le_refl t)
      rw [h₁] at l
      rw [hTG] at r
      apply (l.union r).hasDerivAt
      simp
    · have he : F =ᶠ[𝓝 t] G := (lt_mem_nhds hr).mono fun _ hx => ite_eq_right (not_le_of_gt hx)
      rw [he.self_of_nhds]
      exact (hfG t ⟨hr.le,ht.2⟩).congr_of_eventuallyEq he
  · intro t ht
    rcases lt_trichotomy t T with hl|rfl|hr
    · simpa only [F, ite_eq_left hl.le] using hf' t ⟨ht.1,hl⟩
    · rwa [hTF]
    · simpa only [F, ite_eq_right (not_le_of_gt hr), G] using hg' (t-T) ⟨sub_pos.mpr hr,by linarith [ht.2]⟩


variable {V : Field} {cut r s T : ℝ} {x y : Plane} {z : ℝ → Plane}

theorem axial {x : Plane} (h : x 0 = 0) : x = point (x 1) := by
  funext i
  fin_cases i
  · exact h
  · rfl

theorem neg_velocity (V : Field) (x : Plane) : velocity (-V) x = -velocity V x := by
  ext i
  simp [velocity]

theorem Run.reverse (h : Run V cut x y) : Run (-V) cut y x := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho⟩ := h
  refine ⟨T,hT,fun t => z (T-t), by simpa using h₁, by simpa using h₀, ?_,?_⟩
  · intro t ht
    rw [neg_velocity]
    exact (hz (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).comp_const_sub T t
  · exact fun t ht => ho (T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

theorem cleared {A : Degree.Data} (ha : A.regular) (h : Degree.Leg A cut x y) :
    Run (Degree.clearedField A) cut x y := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho⟩ := h
  let c := fun t => (MvPolynomial.eval (z t) (Degree.denominator A))⁻¹
  have hc : ContinuousOn c (Icc 0 T) :=
    ((Degree.denominator A).continuous_eval.comp_continuousOn
      (fun t ht => (hz t ht).continuousAt.continuousWithinAt)).inv₀
        (fun t _ => (Degree.denominator_pos ha (z t)).ne')
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt z (c t • velocity (Degree.clearedField A) (z t)) t := by
    rw [Degree.cleared_velocity ha,smul_smul,show c t * _ = 1 from
      inv_mul_cancel₀ (Degree.denominator_pos ha (z t)).ne',one_smul]
    exact hz t ht
  obtain ⟨U,hU,e,hl,hr,he⟩ := Degree.reparam_arc hT hc
    (fun t _ => inv_pos.mpr (Degree.denominator_pos ha (z t))) hd
  exact ⟨U,hU,z ∘ e,by simpa [hl] using h₀,by simpa [hr] using h₁,he,
    fun t ht => ho _ ⟨hl ▸ e.strictMono ht.1,hr ▸ e.strictMono ht.2⟩⟩

def Across (V : Field) (r s : ℝ) : Prop :=
  ∃ T > 0, ∃ z : ℝ → Plane, z 0 = point r ∧ z T = point s ∧
    (∀ t ∈ Icc 0 T, HasDerivAt z (velocity V (z t)) t) ∧
    (∀ t ∈ Ioo 0 T, z t 0 ≠ 0)

theorem Across.reverse (h : Across V r s) : Across (-V) s r := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho⟩ := h
  refine ⟨T,hT,fun t => z (T-t),by simpa using h₁,by simpa using h₀,?_,?_⟩
  · intro t ht
    rw [neg_velocity]
    exact (hz (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).comp_const_sub T t
  · exact fun t ht => ho (T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

theorem Across.run (h : Across V r s) : Run V cut (point r) (point s) := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho⟩ := h
  exact ⟨T,hT,z,h₀,h₁,hz,fun t ht => Or.inl (ho t ht)⟩

theorem Run.strict (h : Run V cut (point r) (point s))
    (hr : r < cut) (hs : s < cut)
    (hx : velocity V (point r) 0 ≠ 0) (hy : velocity V (point s) 0 ≠ 0) :
    ∃ T z, Degree.StrictHit V cut r s T z := by
  obtain ⟨T,hT,z,h₀,h₁,hz,ho⟩ := h
  refine ⟨T,z,⟨hr,hs,hx,hT,h₀,h₁,hz,?_⟩,hy,ho⟩
  intro t ht v hv eq
  rcases ho t ht with hn | hp
  · exact hn (congrFun eq 0)
  · rw [eq] at hp
    exact (not_lt_of_ge hv.le) hp

/-- Positive derivatives at all zeros preclude two distinct zeros. -/
private theorem oriented_zeros {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ d > 0, HasDerivAt f d t) : False := by
  have slope_pos (t : ℝ) (ht : t ∈ Icc a b) (hz : f t = 0) :
      ∀ᶠ u in 𝓝[≠] t, 0 < f u / (u-t) := by
    obtain ⟨d,hp,h⟩ := hd t ht hz
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hp)] with u hu
    simpa only [slope_def_field,hz,sub_zero] using hu
  have hp := (slope_pos a ⟨le_rfl,hab.le⟩ ha).filter_mono (nhdsGT_le_nhdsNE a)
  obtain ⟨u,hu,hu₁,hu₂⟩ := (hp.and ((show ∀ᶠ u in 𝓝[>] a, a < u from self_mem_nhdsWithin).and
    ((gt_mem_nhds hab).filter_mono nhdsWithin_le_nhds))).exists
  have hfu : 0 < f u := (div_pos_iff_of_pos_right (sub_pos.mpr hu₁)).mp hu
  have hc' := hc.mono (Icc_subset_Icc (le_of_lt hu₁) le_rfl)
  let S := Icc u b ∩ f ⁻¹' {0}
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v,⟨⟨huv,hvb⟩,hv⟩,hmin⟩ := hk.exists_isLeast ⟨b,⟨hu₂.le,le_rfl⟩,hb⟩
  change f v = 0 at hv
  have huv' : u < v := lt_of_le_of_ne huv (fun e => hfu.ne' (e ▸ hv))
  have hn := (slope_pos v ⟨hu₁.le.trans huv,hvb⟩ hv).filter_mono (nhdsLT_le_nhdsNE v)
  obtain ⟨w,hw,hw₁,hw₂⟩ := (hn.and ((show ∀ᶠ w in 𝓝[<] v, w < v from self_mem_nhdsWithin).and
    ((lt_mem_nhds huv').filter_mono nhdsWithin_le_nhds))).exists
  have hfw : f w < 0 := by rcases div_pos_iff.mp hw with h|h <;> linarith [h.1,h.2]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hw₂.le
    (hc'.mono (Icc_subset_Icc le_rfl (hw₁.le.trans hvb))) ⟨hfw.le,hfu.le⟩
  exact (not_lt_of_ge (hmin ⟨⟨ht.1,ht.2.trans (hw₁.le.trans hvb)⟩,he⟩)) (ht.2.trans_lt hw₁)

def Signs (V : Field) (cut : ℝ) : Prop :=
  (∀ r < cut, velocity V (point r) 0 < 0) ∧ (∀ r, cut < r → 0 < velocity V (point r) 0)

theorem cleared_signs {A : Degree.Data} (ha : A.regular) (hS : A.S.eval 0 = 0) :
    Signs (Degree.clearedField A) (-2*A.R) := by
  refine ⟨fun _ h => Degree.bottom_section_neg ha hS h, ?_⟩
  intro r hr
  change 0 < velocity (Degree.clearedField A) ![0,r] 0
  rw [Degree.cleared_velocity ha,Pi.smul_apply,smul_eq_mul,Degree.bottom_section hS]
  apply mul_pos (Degree.denominator_pos ha _)
  have : -1 < r/(2*A.R) := (lt_div_iff₀ (by linarith [ha.2.2.1])).mpr (by linarith)
  linarith

theorem Signs.once (hv : Signs V cut) {a b : ℝ} (ht : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt z (velocity V (z t)) t)
    (ho : ∀ t ∈ Icc a b, Degree.Away cut (z t))
    (ha : z a 0 = 0) (hb : z b 0 = 0) : False := by
  have hf t (h : t ∈ Icc a b) := hasDerivAt_pi.mp (hd t h) 0
  apply oriented_zeros ht (fun t h => (hf t h).continuousAt.continuousWithinAt) ha hb
  intro t h he
  have hu := (ho t h).resolve_left (not_not.mpr he)
  have hp := hv.2 _ hu
  rw [← axial he] at hp
  exact ⟨_,hp,hf t h⟩

theorem Run.across (h : Run V cut (point r) (point s)) (hv : Signs V cut)
    (htop : cut < r ∨ cut < s) : Across V r s := by
  obtain ⟨T,hT,z,h₀,h₁,hd,ho⟩ := h
  refine ⟨T,hT,z,h₀,h₁,hd,?_⟩
  intro t ht he
  rcases htop with hr|hs
  · apply hv.once ht.1 (fun u hu => hd u ⟨hu.1, hu.2.trans ht.2.le⟩) _
      (congrFun h₀ 0) he
    intro u hu
    rcases hu.1.eq_or_lt with rfl|hp
    · rw [h₀]; exact Or.inr hr
    exact ho u ⟨hp,hu.2.trans_lt ht.2⟩
  · apply hv.once ht.2 (fun u hu => hd u ⟨ht.1.le.trans hu.1,hu.2⟩) _
      he (congrFun h₁ 0)
    intro u hu
    rcases hu.2.eq_or_lt with rfl|hp
    · rw [h₁]; exact Or.inr hs
    exact ho u ⟨ht.1.trans_le hu.1,hp⟩

end Sextic.Gap
