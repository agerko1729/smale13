module

public import Thirteen.Factory.Flow

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open scoped BigOperators
section


open Set Filter Topology

variable {a b c h A V : ℝ} {P U : ℝ → ℝ} (g : Letter)
  (z : ℝ → ℝ) (hz : ∀ v, 0 < z v + g.Q.eval v ∧
    HasDerivAt z (g.c/(z v + g.Q.eval v)) v)

include hz in
theorem from_pass (hh : 0 < h) (hab : a ≤ b) :
    Flow h a b (fun t => -g.Q.eval ((A-t)/(g.c*h))) (fun t => z ((A-t)/(g.c*h))) := by
  let f := fun t => (A-t)/(g.c*h)
  let u := fun t => z (f t)
  have hc := g.hc
  have hd (t : ℝ) : HasDerivAt u (-1/(h*(z (f t)+g.Q.eval (f t)))) t := by
    have hf := ((hasDerivAt_id t).const_sub A).div_const (g.c*h)
    apply ((hz (f t)).2.comp t hf).congr_deriv
    field_simp
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : Antitone u := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_pos hh (hz _).1).le
  exact ⟨hh,hab,hcont.continuousOn,hm.antitoneOn _,fun t _ => by linarith [(hz (f t)).1],
    fun t _ => by simpa only [sub_neg_eq_add] using hd t⟩

include hz in
theorem Flow.contact (hu : Flow h (A-g.c*h*V) (A+g.c*h*V) P U) {δ : ℝ}
    (hin : |U (A+g.c*h*V) - z (-V)| ≤ δ)
    (hc : ∀ v ∈ Icc (-V) V, |P (A-g.c*h*v)+g.Q.eval v| ≤ δ) :
    |U (A-g.c*h*V) - z V| ≤ δ := by
  have hk : 0 < g.c*h := mul_pos g.hc hu.pos
  have h₁ : (A-(A+g.c*h*V))/(g.c*h) = -V := (div_eq_iff hk.ne').mpr (by ring)
  have h₂ : (A-(A-g.c*h*V))/(g.c*h) = V := (div_eq_iff hk.ne').mpr (by ring)
  have hd := from_pass (A := A) g z hz hu.pos hu.bound
  have h := hu.close hd (by simpa only [h₁] using hin) (by
    intro t ht
    let v := (A-t)/(g.c*h)
    have hv : v ∈ Icc (-V) V :=
      ⟨(le_div_iff₀ hk).mpr (by nlinarith only [ht.2]),(div_le_iff₀ hk).mpr (by nlinarith only [ht.1])⟩
    have e : A-g.c*h*v = t := by dsimp only [v]; rw [mul_div_cancel₀ _ hk.ne']; ring
    simpa only [e,sub_neg_eq_add] using hc v hv)
  simpa only [h₂] using h


theorem Flow.tail_bound (hu : Flow h a b P U) {D K : ℝ}
    (_hk : 0 < K) (hd : 0 < D) (hk' : D*c = 2*K)
    (hg : ∀ v, v^2 ≤ K*(1+g.Q.eval v)) (hp : 0 ≤ U b)
    (hV : 0 < V) (hl : 2*K+D ≤ V^2) (far : ∀ t ∈ Icc a b, g.c*h*V ≤ |A-t|)
    (tail : ∀ t ∈ Icc a b, P t ≤ 1-c*g.Q.eval ((A-t)/(g.c*h))) :
    U a-U b ≤ 2*D*g.c/V := by
  apply hu.integral_tail g.hc hd hV far
  intro t ht
  have hi : t ∈ Icc a b := ⟨ht.1.le,ht.2.le⟩
  let v := (A-t)/(g.c*h)
  have hc : 0 < g.c*h := mul_pos g.hc hu.pos
  have hh : V ≤ |v| := by
    rw [show |v| = |A-t|/(g.c*h) by rw [abs_div,abs_of_pos hc]]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm V] using far t hi)
  have hr : 2*K+D ≤ v^2 := hl.trans (by rw [← sq_abs v]; gcongr)
  have hu' := hp.trans (hu.first hi)
  have ht' : D*P t ≤ D-2*K*g.Q.eval v := by
    have hz := mul_le_mul_of_nonneg_left (tail t hi) hd.le
    rwa [mul_sub,mul_one,←mul_assoc,hk'] at hz
  change v^2 ≤ D*(U t-P t)
  nlinarith only [hg v,hr,ht',mul_nonneg hd.le hu']

include hz in
theorem Flow.full (hu : Flow h a b P U) {D K ε x y : ℝ}
    (hk : 0 < K) (hd : 0 < D) (hk' : D*c = 2*K)
    (hg : ∀ v, v^2 ≤ K*(1+g.Q.eval v)) (hp : 0 ≤ U b)
    (hV : 0 < V) (hl : 2*K+D ≤ V^2) (hbnd : 2*D*g.c/V ≤ ε) (he : 0 ≤ ε)
    (left : a ≤ A-g.c*h*V) (right : A+g.c*h*V ≤ b)
    (tail : ∀ t ∈ Icc a b, P t ≤ 1-c*g.Q.eval ((A-t)/(g.c*h)))
    (core : ∀ v ∈ Icc (-V) V, |P (A-g.c*h*v)+g.Q.eval v| ≤ ε)
    (hi : |U b-x| ≤ ε) (h₁ : |z (-V)-x| ≤ ε) (h₂ : |z V-y| ≤ ε) :
    |U a-y| ≤ 5*ε := by
  have hm := mul_pos (mul_pos g.hc hu.pos) hV
  let L := A-g.c*h*V
  let R := A+g.c*h*V
  have hlr : L ≤ R := by dsimp [L,R]; linarith
  have hy := hu.sub le_rfl left (hlr.trans right)
  have hn := hu.sub (left.trans hlr) right le_rfl
  have hc := hu.sub left hlr right
  have far₁ : ∀ t ∈ Icc a L, g.c*h*V ≤ |A-t| := by
    intro t ht
    dsimp only [L] at ht
    linarith [ht.2,le_abs_self (A-t)]
  have far₂ : ∀ t ∈ Icc R b, g.c*h*V ≤ |A-t| := by
    intro t ht
    dsimp only [R] at ht
    linarith [ht.1,neg_le_abs (A-t)]
  have h₃ := (hy.tail_bound g hk hd hk' hg (hp.trans (hu.first ⟨left,hlr.trans right⟩))
    hV hl far₁ (fun t ht => tail t (Icc_subset_Icc le_rfl (hlr.trans right) ht))).trans hbnd
  have h₄ := (hn.tail_bound g hk hd hk' hg hp hV hl far₂
    (fun t ht => tail t (Icc_subset_Icc (left.trans hlr) le_rfl ht))).trans hbnd
  have h₅ := hc.contact g z hz (δ := 3*ε) (by
    rw [abs_le] at hi h₁ ⊢
    constructor <;> linarith [hn.nonneg])
    (fun t ht => (core t ht).trans (by linarith))
  rw [abs_le] at h₂ h₅ ⊢
  constructor <;> linarith [hy.nonneg]


theorem active_transfer {f : Family} {m : ℕ} {B a b A : ℝ}
    (ha : 0 ≤ a) (hA : A ∈ Ioo a b) (hb : b < B) {g : Letter}
    {q : ℕ → Param} {s : ℕ → ℝ} (hq : Path atTop q (0,0))
    (hs : ∀ᶠ i in atTop, 0 < s i) {x y : ℝ} (hx : 0 < x) (hp : g.Pass x y)
    (hin : Tendsto (fun i => f.hi m B (q i) (s i) b / rho m (q i).1) atTop (𝓝 x))
    (hcore : ∀ V ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ v ∈ Icc (-V) V,
      |f.p (q i) (A-g.c*(q i).1*v) / rho m (q i).1 + g.Q.eval v| < ε)
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      f.p (q i) t / rho m (q i).1 ≤ 1 - c*g.Q.eval ((A-t)/(g.c*(q i).1))) :
    Tendsto (fun i => f.hi m B (q i) (s i) a / rho m (q i).1) atTop (𝓝 y) := by
  obtain ⟨c,hc,htail⟩ := htail
  obtain ⟨K,hk,hg⟩ := g.tail
  obtain ⟨z,hzx,hzy,hz⟩ := hp
  let D := 2*K/c
  have hd : 0 < D := by unfold D; positivity
  have hk' : D*c = 2*K := div_mul_cancel₀ _ hc.ne'
  apply Metric.tendsto_nhds.mpr
  intro e he
  let ε := e/6
  have hε : 0 < ε := by unfold ε; positivity
  have hh : ∀ᶠ V : ℝ in atTop,
      0 < V ∧ 2*K+D ≤ V^2 ∧ 2*D*g.c/V ≤ ε ∧ |z (-V)-x| ≤ ε ∧ |z V-y| ≤ ε := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*K+D),
      eventually_ge_atTop (2*D*g.c/ε),
      Metric.tendsto_nhds.mp (hzx.comp tendsto_neg_atTop_atBot) ε hε,
      Metric.tendsto_nhds.mp hzy ε hε] with V h1 h2 h3 h4 h5
    have hv : 0 < V := by linarith
    exact ⟨hv,by nlinarith, (div_le_iff₀ hv).mpr (by
      rw [div_le_iff₀ hε] at h3
      linarith),h4.le,h5.le⟩
  obtain ⟨V,hv,hkV,hdV,h₁,h₂⟩ := hh.exists
  have hw : Tendsto (fun i => g.c*(q i).1*V) atTop (𝓝 0) := by
    simpa using (hq.zero.const_mul g.c).mul_const V
  filter_upwards [hq.flow hs f m ha (hA.1.trans hA.2).le hb,
    htail,hcore V ε hε,hin.eventually (Ioi_mem_nhds hx),Metric.tendsto_nhds.mp hin ε hε,
    hw.eventually (Iio_mem_nhds (sub_pos.mpr hA.1)),
    hw.eventually (Iio_mem_nhds (sub_pos.mpr hA.2))] with i hf ht hu hi hi' hl hr
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hf.full g z hz hk hd hk' hg hi.le hv hkV hdV hε.le
    (by linarith) (by linarith) ht (fun v h => (hu v h).le) hi'.le h₁ h₂) ?_
  dsimp only [ε]
  linarith

theorem inactive_transfer {f : Family} {m : ℕ} {B a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < B) {q : ℕ → Param} {s : ℕ → ℝ}
    (hq : Path atTop q (0,0)) (hs : ∀ᶠ i in atTop, 0 < s i) {x : ℝ} (hx : 0 < x)
    (hin : Tendsto (fun i => f.hi m B (q i) (s i) b / rho m (q i).1) atTop (𝓝 x))
    (htail : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      f.p (q i) t / rho m (q i).1 ≤ 1-c/(q i).1^2) :
    Tendsto (fun i => f.hi m B (q i) (s i) a / rho m (q i).1) atTop (𝓝 x) := by
  obtain ⟨c,hc,htail⟩ := htail
  let u := fun i t => f.hi m B (q i) (s i) t / rho m (q i).1
  have hl : Tendsto (fun i => (b-a)*2*(q i).1/c) atTop (𝓝 0) := by
    simpa using (hq.zero.const_mul ((b-a)*2)).div_const c
  have hh : Tendsto (fun i => 2*(q i).1^2) atTop (𝓝 0) := by
    simpa using (hq.zero.pow 2).const_mul 2
  have hv : ∀ᶠ i in atTop, 0 ≤ u i a-u i b ∧ u i a-u i b ≤ (b-a)*2*(q i).1/c := by
    filter_upwards [hq.flow hs f m ha hab.le hb,htail,hin.eventually (Ioi_mem_nhds hx),
      hh.eventually (Iio_mem_nhds hc)] with i hf ht hi hs
    have hp := hf.pos
    refine ⟨hf.nonneg,?_⟩
    have hbnd := hf.slow (by positivity : 0 < c/(2*(q i).1)) (by
      intro t he
      have he' : t ∈ Icc a b := ⟨he.1.le,he.2.le⟩
      have hu := hi.le.trans (hf.first he')
      have hw := ht t he'
      generalize f.hi m B (q i) (s i) t / rho m (q i).1 = U at hu ⊢
      generalize f.p (q i) t / rho m (q i).1 = P at hw ⊢
      field_simp at hw ⊢
      nlinarith)
    exact hbnd.trans_eq (by field_simp)
  have ht := squeeze_zero' (hv.mono fun _ h => h.1) (hv.mono fun _ h => h.2) hl
  simpa [u] using ht.add hin

end
end Thirteen.Classic.Tuning
