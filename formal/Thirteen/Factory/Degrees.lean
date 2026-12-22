module

public import Thirteen.Factory.Board
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

noncomputable section
namespace Thirteen.Classic.Tuning
open Set Filter Topology
open scoped BigOperators

namespace Wells
open Polynomial

/-- A pair of sides represented by one univariate polynomial of bounded degree. -/
def Lift (d : ℕ) (f : Bool → ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ s t, 0 ≤ t → profile p (sign s) t = f s t

namespace Lift
variable {d e : ℕ} {f g : Bool → ℝ → ℝ}

theorem widen (h : Lift d f) (he : d ≤ e) : Lift e f := by
  obtain ⟨p,hp,he'⟩ := h
  exact ⟨p,hp.trans he,he'⟩

theorem const (x : ℝ) : Lift 0 (fun _ _ => x) :=
  ⟨C x,by simp,fun _ _ _ => by simp [profile]⟩

theorem radial : Lift 2 (fun _ t => t) := by
  refine ⟨C (1/2)*X^2,by rw [natDegree_C_mul_X_pow _ _ (by norm_num)],?_⟩
  intro s t ht
  simp only [profile,eval_mul,eval_C,eval_pow,eval_X,mul_pow,sign_sq,one_mul,
    Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)]
  ring

theorem signed (n : ℕ) (hn : Odd n) : Lift n (fun s t => sign s*xp n t) := by
  refine ⟨X^n,by simp,?_⟩
  intro s t ht
  simp only [profile,eval_pow,eval_X,xp_eq n ht]
  cases s <;> simp [hn.neg_pow]

theorem add (h : Lift d f) (k : Lift d g) : Lift d (fun s t => f s t+g s t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),?_⟩
  intro s t ht
  rw [profile,eval_add]
  exact congrArg₂ (·+·) (ep s t ht) (eq s t ht)

theorem sub (h : Lift d f) (k : Lift d g) : Lift d (fun s t => f s t-g s t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  refine ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),?_⟩
  intro s t ht
  rw [profile,eval_sub]
  exact congrArg₂ (·-·) (ep s t ht) (eq s t ht)

theorem mul (h : Lift d f) (k : Lift e g) : Lift (d+e) (fun s t => f s t*g s t) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),?_⟩
  intro s t ht
  rw [profile,eval_mul]
  exact congrArg₂ (·*·) (ep s t ht) (eq s t ht)

theorem scale (h : Lift d f) (a : ℝ) : Lift d (fun s t => a*f s t) := by
  simpa only [zero_add] using (const a).mul h

theorem divide (h : Lift d f) (a : ℝ) : Lift d (fun s t => f s t/a) := by
  simpa only [add_zero,div_eq_mul_inv] using h.mul (const a⁻¹)

theorem pow (h : Lift d f) (n : ℕ) : Lift (n*d) (fun s t => (f s t)^n) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨p^n,natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp),?_⟩
  intro s t ht
  rw [profile, eval_pow]
  exact congrArg (·^n) (ep s t ht)

theorem sum {ι : Type} {f : ι → Bool → ℝ → ℝ} (u : Finset ι)
    (h : ∀ i ∈ u, Lift d (f i)) : Lift d (fun s t => ∑ i ∈ u, f i s t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (const 0).widen (Nat.zero_le d)
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type} {f : ι → Bool → ℝ → ℝ} (u : Finset ι)
    (h : ∀ i ∈ u, Lift d (f i)) : Lift (u.card*d) (fun s t => ∏ i ∈ u, f i s t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm _ d]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem offset (a : ℝ) : Lift 2 (fun _ t => t-a) :=
  radial.sub ((const a).widen (by decide))

end Lift
end Wells
namespace Wells
open Polynomial

def sizeA (m n : ℕ) := 2+(n+1)*(power m*2)
def sizeB (m n : ℕ) := 50*(m+3)*(n+1)

variable (m n : ℕ)

theorem bg_lift : Lift (sizeA m n) (fun _ t => background m n t) := by
  have h := Lift.prod (Finset.univ : Finset (Fin (n+1)))
    (fun i _ => (Lift.offset (center i)).pow (power m))
  simp only [Finset.card_fin] at h
  exact ((Lift.offset _).mul h).divide _

theorem tilt_lift : Lift (7+2*sizeA m n) (fun s t => sign s * tilt m n t) := by
  have hh := ((Lift.const 7).widen (by decide : 0 ≤ 2)).sub (Lift.radial.scale 5)
  have h := ((Lift.signed 5 (by decide)).mul hh).mul ((bg_lift m n).pow 2)
  simpa only [tilt,mul_assoc,show 5+2=7 from rfl] using h

theorem bare_lift (y : Knobs) : Lift (sizeB m n) (fun s t => bare m n (sign s) y t) := by
  have hb : 7+2*sizeA m n+4 ≤ sizeB m n := by unfold sizeA sizeB power; nlinarith
  have h0 := (bg_lift m n).widen (show sizeA m n ≤ sizeB m n by omega)
  have h1 := (tilt_lift m n).widen (show 7+2*sizeA m n ≤ sizeB m n by omega)
  have h2 := ((tilt_lift m n).mul ((Lift.offset 1).pow 2)).widen hb
  have h := h0.add ((h1.scale y.1).add (h2.scale y.2))
  convert h using 1
  funext s t
  unfold bare lever
  ring

theorem weight_lift (i : Site n) : Lift (4+power m*(5+n*2)) (weight m i) := by
  have h0 := Lift.prod (Finset.univ.erase i.2) (fun j _ => Lift.offset (center j))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_fin,Nat.add_sub_cancel] at h0
  have h1 := (Lift.signed 5 (by decide)).add
    ((Lift.const (sign i.1*xp 5 (center i.2))).widen (by decide))
  have h2 : Lift (5+n*2) (spoke i) := h1.mul h0
  exact (((Lift.offset _).divide _).pow 2).mul ((h2.divide _).pow (power m))

theorem kernel_lift (g : Option Letter) (x h : ℝ) :
    Lift (m*2) (fun _ t => kernel m g x h t) := by
  cases g with
  | none => exact (Lift.const _).widen (by omega)
  | some g =>
    have h1 := (((Lift.const x).widen (by decide : 0 ≤ 2)).sub Lift.radial).divide g.c
    apply Lift.sum
    intro j hj
    exact ((h1.pow j).scale _).widen (by have := Finset.mem_range.mp hj; omega)

theorem layer_lift (K : Board m n) (i : Site n) (h : ℝ) :
    Lift (sizeB m n) (fun s t => layer K s i h t) := by
  exact ((weight_lift m n i).mul (kernel_lift m _ _ h)).widen
    (by unfold sizeB power; nlinarith)

theorem residual_lift (K : Board m n) (q : Param) :
    Lift (sizeB m n) (fun s t => bare m n (sign s) q.2 t - ∑ i, layer K s i q.1 t) :=
  (bare_lift m n _).sub (Lift.sum _ (fun i _ => layer_lift m n K i _))

end Wells
namespace Wells
open Polynomial
variable {D m n : ℕ}

theorem encode (K : Board m n) (q : Param) (hq : 0 < q.1)
    (hD : Odd D) (hd : 100*(m+3)*(n+1) ≤ D) :
    ∃ F : Polynomial ℝ, F.natDegree = D ∧ 0 < F.leadingCoeff ∧
      ∀ s t, 0 ≤ t → profile F (sign s) t = formula K D s q t := by
  have h₂ : 2 + sizeB m n ≤ D := by unfold sizeB; nlinarith
  have h₂' : 2 ≤ D := by omega
  have hodd : Odd (D-2) := (Nat.odd_sub h₂').mpr ⟨fun _ => by decide,fun _ => hD⟩
  let a := q.1 * rho m q.1
  have ha : 0 < a := mul_pos hq (rho_pos m hq)
  have h := ((residual_lift m n K q).widen (show sizeB m n ≤ D-2 by omega)).sub
    ((Lift.signed (D-2) hodd).scale (a*(2*summit m n)))
  obtain ⟨p,hp,he⟩ := h
  let v := C a * X^D
  have hv : v.natDegree = D := natDegree_C_mul_X_pow D a ha.ne'
  have hv' : v.leadingCoeff = a := leadingCoeff_C_mul_X_pow a D
  have hl : p.natDegree < v.natDegree := by omega
  refine ⟨v+p,by rw [natDegree_add_eq_left_of_natDegree_lt hl,hv],
    by rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hl),hv']; exact ha,?_⟩
  intro s t ht
  have hs : (sign s * Real.sqrt (2*t))^(D-2) = sign s * xp (D-2) t := by
    rw [xp_eq _ ht]
    cases s <;> simp [hodd.neg_pow]
  have hv'' : profile v (sign s) t = a * (sign s * xp (D-2) t) * (2*t) := by
    unfold v profile
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    rw [show (sign s * Real.sqrt (2*t))^D =
      (sign s * Real.sqrt (2*t))^(D-2) * (sign s * Real.sqrt (2*t))^2 by
        rw [← pow_add,Nat.sub_add_cancel h₂'],hs,mul_pow,sign_sq,one_mul,Real.sq_sqrt (by positivity)]
    ring
  rw [profile,eval_add]
  change profile v (sign s) t + profile p (sign s) t = _
  rw [hv'',he s t ht]
  unfold formula surplus a
  ring

end Wells

end Thirteen.Classic.Tuning
