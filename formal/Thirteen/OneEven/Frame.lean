module

public import Thirteen.OneEven.Slot
public import Thirteen.OneEven.Board
public import Thirteen.OneEven.Opposite

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

variable {m n : ℕ} (K : Wells.Board m n)

def token (i : Site n) (h t : ℝ) := Wells.kernel m (K.entry i) (center i) h t

@[simp] theorem token_zero (i : Site n) (t : ℝ) : token K i 0 t = 0 := Wells.kernel_zero ..
theorem token_sm (i : Site n) : ContDiff ℝ 2 (Function.uncurry (token K i)) :=
  Wells.kernel_smooth m (K.entry i) (center i)
theorem token_nn (i : Site n) {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ token K i h t := by
  unfold token
  cases he : K.entry i with
  | none => exact (pow_pos hh _).le
  | some g =>
    rw [Wells.kernel_value g (K.degree i g he) _ _ hh.ne']
    exact mul_nonneg (rho_pos m hh).le (g.nonneg _)

def layers (s : Bool) (h t : ℝ) := ∑ i : Site n, slot m i (arg s t)*token K i h t
theorem layers_sm (s : Bool) : ContDiff ℝ 2 (Function.uncurry (layers K s)) := by
  have h (i : Site n) : ContDiff ℝ 2 (fun u : ℝ × ℝ => slot m i (arg s u.2)) :=
    ((slot_sm m i).comp (arg_sm s)).comp contDiff_snd
  unfold Function.uncurry layers
  apply ContDiff.sum
  intro i _
  exact (h i).mul (token_sm K i)
@[simp] theorem layers_zero (s : Bool) (t : ℝ) : layers K s 0 t = 0 := by simp [layers]
@[simp] theorem layers_one (s : Bool) (h : ℝ) : layers K s h 1 = 0 := by simp [layers]

def formula (s : Bool) (q : Param) (t : ℝ) :=
  (plate m n).body s q.2 t - layers K s q.1 t + layers K (!s) q.1 t

@[simp] theorem formula_zero (s : Bool) (y : Knobs) :
    formula K s (0,y) = (plate m n).body s y := by ext t; simp [formula]
@[simp] theorem formula_one (s : Bool) (q : Param) : formula K s q 1 = 0 := by simp [formula]
theorem formula_sum (s : Bool) (q : Param) (t : ℝ) :
    formula K s q t + formula K (!s) q t = 2*(t-1) := by
  simp only [formula,Bool.not_not]
  linarith [(plate m n).total s q.2 t]
theorem formula_sm (s : Bool) : ContDiff ℝ 2 (Function.uncurry (formula K s)) := by
  have h : ContDiff ℝ 2 (fun x : Param × ℝ => (x.1.2,x.2)) := by fun_prop
  have h' : ContDiff ℝ 2 (fun x : Param × ℝ => (x.1.1,x.2)) := by fun_prop
  have H := ((plate m n).body_sm s).comp h
  have G (r : Bool) := (layers_sm K r).comp h'
  change ContDiff ℝ 2 (fun x : Param × ℝ => (plate m n).body s x.1.2 x.2) at H
  change ∀ r, ContDiff ℝ 2 (fun x : Param × ℝ => layers K r x.1.1 x.2) at G
  unfold Function.uncurry formula
  exact (H.sub (G s)).add (G (!s))

def family (s : Bool) : Family := ⟨formula K s,formula_sm K s⟩
@[simp] theorem family_zero (s : Bool) (y : Knobs) :
    (family K s).p (0,y) = (plate m n).body s y := formula_zero K s y

theorem family_cost (s : Bool) {r : ℝ} (hr : r ∈ Icc (-1) 1) {a b : ℝ} (hab : a < b) :
    ∀ᶠ q in incoming (r,sign s), cost (family K (!s)) m 1 a b q < cost (family K s) m 1 a b q := by
  have h₁ := (plate m n).other_cost s hr hab (m := m) (family_zero K (!s) _)
  have h₂ := (plate m n).own_cost s hr hab (m := m) (family_zero K s _)
  filter_upwards [h₁,h₂] with q h h'
  exact h.trans h'

theorem board_of {D : ℕ} {u v : List Letter}
    (hp : ∀ q : Param, 0 < q.1 → ∃ F : Polynomial ℝ,
      F.natDegree < D ∧ F.coeff 1 = 0 ∧ (∀ x, F.eval x + F.eval (-x) = 2*F.eval 0+x^2) ∧
      ∀ t, 0 ≤ t → profile F 1 t = formula K true q t ∧ profile F (-1) t = formula K false q t)
    (hu : Acts (family K true) m u) (hv : Acts (family K false) m v) :
    Nonempty (Board D m u v) := by
  let P := plate m n
  refine ⟨⟨family K true,family K false,
    fun y hy => P.crest true hy (family_zero K true y),
    fun y hy => P.crest false hy (family_zero K false y),?_,?_,?_,?_,?_,?_,hp,hu,hv⟩⟩
  · intro r hr
    simpa only [family_zero,Wells.sign_false,Bool.not_false] using P.level false hr
  · intro r hr
    simpa only [family_zero,Wells.sign_true,Bool.not_true] using P.level true hr
  · intro h _ y z hy r t ht
    have h₁ := P.rises (r := r) hy.le (t := t) ⟨ht.1,by linarith [ht.2]⟩
    exact ⟨add_le_add_left (sub_le_sub_right h₁.1 _) _,add_le_add_left (sub_le_sub_right h₁.2 _) _⟩
  · intro h _ y z hy r t ht
    have h₁ := P.rising (r := r) hy (t := t) ⟨ht.1,by linarith [ht.2]⟩
    exact add_lt_add_left (sub_lt_sub_right h₁ _) _
  · exact fun t ht a b hab => family_cost K false ht hab
  · exact fun t ht a b hab => family_cost K true ht hab

end Thirteen.Classic.OneEven
