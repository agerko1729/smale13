module

public import Thirteen.Lie.Germs
public import Thirteen.Tuning.Stage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Word Filter Set Topology Classic Jet

abbrev right : Filter ℝ := 𝓝[>] (0 : ℝ)

/-- Peano error of a given order through a varying positive parameter. -/
def Close (t : ℝ → ℝ) (n : ℕ) (a b : ℝ → ℝ) :=
  ∃ e : ℝ → ℝ, Tendsto e right (𝓝 0) ∧
    ∀ᶠ h in right, a h = b h + (t h)^n * e h

theorem Close.refl (t a : ℝ → ℝ) (n : ℕ) : Close t n a a :=
  ⟨fun _ => 0,tendsto_const_nhds, by simp⟩

theorem Close.time {t a b : ℝ → ℝ} {n : ℕ} {c : ℝ} (h : Close t n a b) (hc : c ≠ 0) :
    Close (fun x => c*t x) n a b := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨fun x => e x / c^n, by simpa using he.div_const (c^n), ?_⟩
  filter_upwards [h] with x hx
  rw [hx,mul_pow]
  field_simp

theorem Close.untime {t a b : ℝ → ℝ} {n : ℕ} {c : ℝ}
    (h : Close (fun x => c*t x) n a b) : Close t n a b := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨fun x => c^n * e x, by simpa using he.const_mul (c^n), ?_⟩
  filter_upwards [h] with x hx
  rw [hx,mul_pow]
  ring

def Fits (Q L : ℕ) (w : List Letter) :=
  w.length ≤ L ∧ ∀ g ∈ w, g.Q.natDegree ≤ Q

theorem fits_append {Q L M : ℕ} {w v : List Letter}
    (h : Fits Q L w) (k : Fits Q M v) : Fits Q (L+M) (w++v) := by
  refine ⟨by simpa using Nat.add_le_add h.1 k.1,fun g hg => ?_⟩
  exact (List.mem_append.mp hg).elim (h.2 g) (k.2 g)

theorem passes_append {w v : List Letter} {x y z : ℝ}
    (h : Passes w x y) (k : Passes v y z) : Passes (w ++ v) x z := by
  induction w generalizing x with
  | nil => exact (show x = y from h) ▸ k
  | cons g w ih =>
    obtain ⟨u, hu, hv⟩ := h
    exact ⟨u, hu, ih hv⟩

/-- A family of words has the indicated symbolic jet to accuracy n.
Physical inlets and outlets are compared to exponentials of the labels. -/
def Run (Q L n : ℕ) (P : Jet) :=
  ∃ w : ℝ → List Letter, (∀ h, Fits Q L (w h)) ∧
  ∀ (t x y : ℝ → ℝ) (x₀ : ℝ), Tendsto t right right → Tendsto x right (𝓝 x₀) →
    Close t n y (fun h => Real.exp (x h)) →
    ∃ z, (∀ᶠ h in right, Passes (w (t h)) (y h) (z h)) ∧
      Close t n z (fun h => Real.exp (P.go (t h) (x h)))

variable {Q L M n : ℕ} {P Y : Jet}

theorem run_unit : Run Q 0 n unit :=
  ⟨fun _ => [],by simp [Fits],fun _ _ y _ _ _ hy =>
    ⟨y,Eventually.of_forall (fun _ => rfl),hy⟩⟩

theorem Run.mono (h : Run Q L n P) (hm : L ≤ M) : Run Q M n P := by
  obtain ⟨w,h,h'⟩ := h
  exact ⟨w,fun t => ⟨(h t).1.trans hm,(h t).2⟩,h'⟩

theorem Run.chain (h : Run Q L n P) (k : Run Q M n Y) : Run Q (L+M) n (P ▷ Y) := by
  obtain ⟨w,h,hw⟩ := h
  obtain ⟨v,k,hv⟩ := k
  refine ⟨fun t => w t ++ v t,fun t => fits_append (h t) (k t), ?_⟩
  intro t x y x₀ ht hx hy
  obtain ⟨z,hz,dz⟩ := hw t x y x₀ ht hx hy
  have hp := (P.sym.cont x₀).tendsto.comp ((ht.mono_right nhdsWithin_le_nhds).prodMk_nhds hx)
  obtain ⟨u,hu,du⟩ := hv t _ z _ ht hp dz
  exact ⟨u,(hz.and hu).mono fun _ ⟨a,b⟩ => passes_append a b,du⟩


theorem Run.time (h : Run Q L n P) {c : ℝ} (hc : 0 < c) : Run Q L n (P.time c) := by
  obtain ⟨w,h,hw⟩ := h
  refine ⟨fun t => w (c*t),fun t => h _,?_⟩
  intro t x y x₀ ht hx hy
  have hi : Tendsto (fun u => c * t u) right right := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (ht.mono_right nhdsWithin_le_nhds).const_mul c
    · filter_upwards [ht.eventually self_mem_nhdsWithin] with z hz
      exact mul_pos hc hz
  obtain ⟨z,hz,dz⟩ := hw _ _ _ _ hi hx (hy.time hc.ne')
  exact ⟨z,hz,dz.untime⟩

theorem Run.tails (h : Run Q L n P) (k : Run Q L n Y) (s : ℕ) :
    ∃ l, L+l ≤ 2^s*L ∧ Run Q l n (Jet.tails P Y s).1 ∧ Run Q l n (Jet.tails P Y s).2 := by
  induction s with
  | zero => exact ⟨0, by simp,run_unit,run_unit⟩
  | succ s ih =>
    obtain ⟨a,ha,h₁,h₂⟩ := ih
    exact ⟨a+(L+a),by rw [pow_succ]; nlinarith only [ha],h₁.chain (k.chain h₂),h₂.chain (h.chain h₁)⟩

variable {r s : ℕ} {f g : ℝ → ℝ}

def Makes (Q n r L : ℕ) (f : ℝ → ℝ) :=
  0 < r ∧ ∃ P Y, Run Q L n P ∧ Run Q L n Y ∧ P.Diff Y (2*r) f

theorem makes_zero (hr : 0 < r) : Makes Q n r 0 (fun _ => 0) :=
  ⟨hr,unit,unit,run_unit,run_unit,diff_self unit _⟩

theorem Makes.mono (h : Makes Q n r L f) (hl : L ≤ M) : Makes Q n r M f := by
  obtain ⟨hr,p,q,hp,hq,hd⟩ := h
  exact ⟨hr,p,q,hp.mono hl,hq.mono hl,hd⟩

theorem Makes.neg (h : Makes Q n r L f) : Makes Q n r L (fun x => -f x) := by
  obtain ⟨hr,p,q,hp,hq,hd⟩ := h
  exact ⟨hr,q,p,hq,hp,hd.symm⟩

theorem Makes.scalePos (h : Makes Q n r L f) {c : ℝ} (hc : 0 < c) :
    Makes Q n r L (fun x => c * f x) := by
  obtain ⟨hr,p,q,hp,hq,hd⟩ := h
  let a := c ^ ((↑(2*r) : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have ea : a^(2*r) = c := Real.rpow_inv_natCast_pow hc.le (by omega)
  exact ⟨hr,_,_,hp.time ha,hq.time ha,by simpa only [ea] using hd.time a⟩

theorem Makes.scale (h : Makes Q n r L f) (c : ℝ) :
    Makes Q n r L (fun x => c * f x) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simpa using (h.scalePos (neg_pos.mpr hc)).neg
  · simpa using (makes_zero (Q := Q) (n := n) h.1).mono (Nat.zero_le L)
  · exact h.scalePos hc

theorem Makes.add (h : Makes Q n r L f) (k : Makes Q n r M g) :
    Makes Q n r (L+M) (fun x => f x + g x) := by
  obtain ⟨hr,p,q,hp,hq,hd⟩ := h
  obtain ⟨_,a,b,ha,hb,he⟩ := k
  exact ⟨hr,_,_,hp.chain ha,hq.chain hb,hd.compose he⟩

theorem Makes.bracket (h : Makes Q n r L f) (k : Makes Q n s M g) :
    Makes Q n (r+s) (2^(2*s+1)*(L+M)) (Sums.lie f g) := by
  obtain ⟨hr,p,q,hp,hq,hd⟩ := h
  obtain ⟨_,a,b,ha,hb,he⟩ := k
  obtain ⟨l,hl,hu,hv⟩ := (hp.chain hb).tails (hq.chain hb) (2*s+1)
  refine ⟨by omega,_,_,((hp.chain ha).chain hu).mono hl,((hq.chain ha).chain hv).mono hl,?_⟩
  rw [Nat.mul_add]
  exact hd.bracket he

end
end Thirteen.Lie
