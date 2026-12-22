module

public import Thirteen.OneEven.Frame
public import Thirteen.Integral.Words

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning Polynomial
open Wells (Site sign)
open scoped BigOperators

/-- Both profiles are evaluations of a single real polynomial. -/
def Rep (d : ℕ) (f : Bool → ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ s t, 0 ≤ t → profile P (sign s) t = f s t

namespace Rep
variable {d e : ℕ} {f g : Bool → ℝ → ℝ}

theorem mono (hf : Rep d f) (h : d ≤ e) : Rep e f := by
  obtain ⟨P,hp,he⟩ := hf
  exact ⟨P,hp.trans h,he⟩

theorem const (c : ℝ) (d : ℕ) : Rep d (fun _ _ => c) :=
  ⟨C c,by simp,fun _ _ _ => eval_C⟩

theorem time : Rep 2 (fun _ t => t) := by
  refine ⟨C (1/2)*X^2,by compute_degree!,?_⟩
  intro s t ht
  simp only [profile,eval_mul,eval_C,eval_pow,eval_X,mul_pow,Wells.sign_sq,one_mul,
    Real.sq_sqrt (by linarith : 0 ≤ 2*t)]
  ring

theorem point : Rep 5 arg := by
  refine ⟨X^5,by simp,?_⟩
  intro s t ht
  simp only [profile,eval_pow,eval_X,mul_pow,arg,z_eq ht]
  cases s <;> norm_num

theorem neg (hf : Rep d f) : Rep d (fun s t => -f s t) := by
  obtain ⟨P,hp,he⟩ := hf
  exact ⟨-P,by simpa using hp,fun s t ht => by simpa [profile] using congrArg Neg.neg (he s t ht)⟩

theorem flip (hf : Rep d f) : Rep d (fun s t => f (!s) t) := by
  obtain ⟨P,hp,he⟩ := hf
  exact ⟨P.comp (-X),by simpa [natDegree_comp] using hp,fun s t ht => by simpa [profile] using he (!s) t ht⟩

theorem add (hf : Rep d f) (hg : Rep d g) : Rep d (fun s t => f s t+g s t) := by
  obtain ⟨P,hp,he⟩ := hf
  obtain ⟨Q,hq,he'⟩ := hg
  exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hp hq),
    fun s t ht => by simp only [← he s t ht,←he' s t ht,profile,eval_add]⟩

theorem sub (hf : Rep d f) (hg : Rep d g) : Rep d (fun s t => f s t-g s t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sub' (hf : Rep d f) (hg : Rep e g) : Rep (d+e) (fun s t => f s t-g s t) :=
  (hf.mono (by omega)).sub (hg.mono (by omega))

theorem mul (hf : Rep d f) (hg : Rep e g) : Rep (d+e) (fun s t => f s t*g s t) := by
  obtain ⟨P,hp,he⟩ := hf
  obtain ⟨Q,hq,he'⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (add_le_add hp hq),
    fun s t ht => by simp only [← he s t ht,←he' s t ht,profile,eval_mul]⟩

theorem cmul (hf : Rep d f) (c : ℝ) : Rep d (fun s t => c*f s t) := by
  simpa only [zero_add] using (const c 0).mul hf

theorem divc (hf : Rep d f) (c : ℝ) : Rep d (fun s t => f s t / c) := by
  simpa only [div_eq_mul_inv,add_zero] using hf.mul (const c⁻¹ 0)

theorem pow (hf : Rep d f) (p : ℕ) : Rep (p*d) (fun s t => f s t^p) := by
  induction p with
  | zero => simpa using const 1 0
  | succ n ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul hf

theorem prod {ι : Type*} {f : ι → Bool → ℝ → ℝ} (j : Finset ι) (hf : ∀ i ∈ j, Rep d (f i)) :
    Rep (j.card*d) (fun s t => ∏ i ∈ j, f i s t) := by
  classical
  induction j using Finset.induction with
  | empty => simpa using const 1 0
  | @insert i j he ih =>
    have h := (hf i (by simp)).mul (ih fun a ha => hf a (by simp [ha]))
    simpa [he,add_mul,add_comm] using h

theorem sum {ι : Type*} {f : ι → Bool → ℝ → ℝ} (j : Finset ι) (hf : ∀ i ∈ j, Rep d (f i)) :
    Rep d (fun s t => ∑ i ∈ j, f i s t) := by
  classical
  induction j using Finset.induction with
  | empty => simpa using const 0 d
  | @insert i j he ih =>
    have h := (hf i (by simp)).add (ih fun a ha => hf a (by simp [ha]))
    simpa [he] using h

theorem bell (hf : Rep d f) (p : ℕ) :
    Rep ((p^2+1)*(2*d)) (fun s t => OneEven.bell p (f s t)) :=
  ((const 1 (2*d)).sub ((hf.pow 2).divc 4096)).pow (p^2+1)

end Rep
end Thirteen.Classic.OneEven
