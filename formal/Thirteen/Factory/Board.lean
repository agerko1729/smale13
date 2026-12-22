module

public import Thirteen.Factory.Shape

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells

def sign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem sign_false : sign false = -1 := rfl
theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num
theorem sign_ne (s : Bool) : sign s ≠ 0 := by cases s <;> norm_num

abbrev Site (n : ℕ) := Bool × Fin (n+1)

structure Board (m n : ℕ) where
  entry : Site n → Option Letter
  degree : ∀ i g, entry i = some g → g.Q.natDegree ≤ m

/-- A stable weight vanishing to high order at all other signed centers,
and equal to one at its own center. -/
def spoke {n : ℕ} (i : Site n) (s : Bool) (t : ℝ) :=
  (sign s*xp 5 t + sign i.1*xp 5 (center i.2)) *
    ∏ j ∈ Finset.univ.erase i.2, (t-center j)

def weight {n : ℕ} (m : ℕ) (i : Site n) (s : Bool) (t : ℝ) :=
  ((t-summit m n)/(center i.2-summit m n))^2 *
    (spoke i s t / spoke i i.1 (center i.2))^power m

variable {m n : ℕ}

theorem spoke_smooth (i : Site n) (s : Bool) : ContDiff ℝ 2 (spoke i s) :=
  ((contDiff_const.mul (xp_smooth (by decide))).add contDiff_const).mul
    (contDiff_prod fun _ _ => contDiff_id.sub contDiff_const)

theorem weight_smooth (m : ℕ) (i : Site n) (s : Bool) : ContDiff ℝ 2 (weight m i s) :=
  (((contDiff_id.sub contDiff_const).div_const _).pow 2).mul
    (((spoke_smooth i s).div_const _).pow _)

theorem spoke_ne (i : Site n) (t : ℝ) (h : t ∈ cell i.2) : spoke i i.1 t ≠ 0 := by
  unfold spoke
  apply mul_ne_zero
  · rw [← mul_add]
    apply mul_ne_zero (sign_ne _)
    have hn := (cell_bounds i.2).1.trans h.1
    exact (add_pos_of_nonneg_of_pos (by unfold xp; positivity)
      (xp_pos 5 (center_bounds i.2).1)).ne'
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (cell_unique (he ▸ h)))

theorem spoke_zero {i j : Site n} (h : i ≠ j) : spoke i j.1 (center j.2) = 0 := by
  unfold spoke
  by_cases he : j.2 = i.2
  · have hs : sign j.1 = -sign i.1 := by
      have hi : j.1 ≠ i.1 := fun hh => h (Prod.ext hh.symm he.symm)
      cases h₁ : j.1 <;> cases h₂ : i.1 <;> simp_all
    rw [he,hs]
    ring
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) (sub_self _),mul_zero]

theorem weight_nonneg (m : ℕ) (i : Site n) (s : Bool) (t : ℝ) : 0 ≤ weight m i s t :=
  mul_nonneg (sq_nonneg _) ((power_even _).pow_nonneg _)

theorem weight_pos (m : ℕ) (i : Site n) {t : ℝ} (ht : t ∈ cell i.2) :
    0 < weight m i i.1 t := by
  have hb := (summit_bounds m n).1
  have hi := (center_bounds i.2).2
  have hj := ht.2.trans (cell_bounds i.2).2
  apply mul_pos (sq_pos_of_ne_zero (div_ne_zero (by linarith) (by linarith)))
  exact lt_of_le_of_ne ((power_even _).pow_nonneg _)
    (pow_ne_zero _ (div_ne_zero (spoke_ne i _ ht)
      (spoke_ne i _ (Ioo_subset_Icc_self (center_inner _))))).symm

@[simp] theorem weight_one (m : ℕ) (i : Site n) : weight m i i.1 (center i.2) = 1 := by
  have hb : center i.2 - summit m n ≠ 0 := by linarith [(summit_bounds m n).1,(center_bounds i.2).2]
  simp [weight,hb,spoke_ne i _ (Ioo_subset_Icc_self (center_inner _))]

/-- Homogeneous extension across h = 0 of the shrinking profile at a well. -/
def kernel (m : ℕ) (g : Option Letter) (a h t : ℝ) :=
  match g with
  | none => h^(2*m+2)
  | some e => ∑ j ∈ Finset.range (m+1), e.Q.coeff j * h^(2*m+4-j) * ((a-t)/e.c)^j

theorem kernel_zero (m : ℕ) (g : Option Letter) (a t : ℝ) : kernel m g a 0 t = 0 := by
  cases g with
  | none => simp [kernel]
  | some g =>
    apply Finset.sum_eq_zero
    intro j hj
    rw [zero_pow (by have := Finset.mem_range.mp hj; omega),mul_zero,zero_mul]

theorem kernel_smooth (m : ℕ) (g : Option Letter) (a : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (kernel m g a)) := by
  cases g <;> unfold Function.uncurry kernel <;> fun_prop

theorem kernel_value {m : ℕ} (g : Letter) (hg : g.Q.natDegree ≤ m) (a t : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    kernel m (some g) a h t = rho m h * g.Q.eval ((a-t)/(g.c*h)) := by
  rw [Polynomial.eval_eq_sum_range' (by omega : g.Q.natDegree < m+1),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hl : j ≤ 2*m+4 := by have := Finset.mem_range.mp hj; omega
  have he : rho m h = h^(2*m+4-j)*h^j := by rw [rho,← pow_add,Nat.sub_add_cancel hl]
  rw [he]
  simp only [div_pow,mul_pow]
  have hc := g.hc.ne'
  field_simp

def layer (K : Board m n) (s : Bool) (i : Site n) (h t : ℝ) : ℝ :=
  weight m i s t * kernel m (K.entry i) (center i.2) h t

theorem layer_nonneg (K : Board m n) (s : Bool) (i : Site n) (h t : ℝ) (hh : 0 < h) :
    0 ≤ layer K s i h t := by
  unfold layer
  apply mul_nonneg (weight_nonneg ..)
  cases he : K.entry i with
  | none => exact (pow_pos hh _).le
  | some g =>
    rw [kernel_value g (K.degree i g he) _ _ hh.ne']
    exact mul_nonneg (rho_pos m hh).le (g.nonneg _)

def surplus (D m n : ℕ) (s : Bool) (t : ℝ) : ℝ :=
  2*(t-summit m n)*sign s * xp (D-2) t

def formula (K : Board m n) (D : ℕ) (s : Bool) (p : Param) (t : ℝ) : ℝ :=
  bare m n (sign s) p.2 t - (∑ i, layer K s i p.1 t) +
    p.1*rho m p.1*surplus D m n s t

theorem surplus_smooth (D m n : ℕ) (s : Bool) (hD : 6 ≤ D) :
    ContDiff ℝ 2 (surplus D m n s) :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul contDiff_const).mul
    (xp_smooth (by omega))

theorem formula_smooth (K : Board m n) (D : ℕ) (s : Bool) (hD : 6 ≤ D) :
    ContDiff ℝ 2 (Function.uncurry (formula K D s)) := by
  have ha : ContDiff ℝ 2 (fun z : Param × ℝ => bare m n (sign s) z.1.2 z.2) :=
    ((smooth m n).comp contDiff_snd).add (contDiff_const.mul
      ((contDiff_fst.snd.fst.mul ((tilt_smooth m n).comp contDiff_snd)).add
        (contDiff_fst.snd.snd.mul ((lever_smooth m n).comp contDiff_snd))))
  have hb (i : Site n) : ContDiff ℝ 2 (fun z : Param × ℝ => layer K s i z.1.1 z.2) :=
    ((weight_smooth m i s).comp contDiff_snd).mul
      ((kernel_smooth m _ _).comp (contDiff_fst.fst.prodMk contDiff_snd))
  exact (ha.sub (ContDiff.sum (fun i _ => hb i))).add
    ((contDiff_fst.fst.mul (contDiff_fst.fst.pow _)).mul ((surplus_smooth D m n s hD).comp contDiff_snd))

def family (K : Board m n) (D : ℕ) (hD : 6 ≤ D) (s : Bool) : Family :=
  ⟨formula K D s,formula_smooth K D s hD⟩

theorem formula_zero (K : Board m n) (D : ℕ) (s : Bool) (y : Knobs) :
    formula K D s (0,y) = bare m n (sign s) y := by
  funext t
  simp [formula,layer,kernel_zero]

theorem formula_summit (K : Board m n) (D : ℕ) (s : Bool) (p : Param) :
    formula K D s p (summit m n) = 0 := by
  simp [formula,layer,weight,bare,surplus,summit_zero]

end Wells

end Thirteen.Classic.Tuning
