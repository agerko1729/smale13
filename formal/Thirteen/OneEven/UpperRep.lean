module

public import Thirteen.OneEven.Rep

@[expose] public section

noncomputable section
namespace Thirteen.Classic.OneEven
open Set Filter Topology Tuning
open Wells (Site sign)
open scoped BigOperators

def bellD (p : ℕ) := (p^2+1)*10
def shieldD (p : ℕ) := 2*(bellD p+10)
def knotD (m n : ℕ) := bellD (scale m n)+(sites n+2)*(flat m*shieldD (scale m n))
def holdD (m n : ℕ) := flat m*knotD m n
def restD (m n : ℕ) := sites n*holdD m n
def slotD (m n : ℕ) := knotD m n + restD m n

theorem bellRep (p : ℕ) (c : ℝ) : Rep (bellD p) (fun s t => bell p (arg s t-c)) :=
  (Rep.point.sub (Rep.const c 5)).bell p

theorem shieldRep (p : ℕ) (c d : ℝ) : Rep (shieldD p) (fun s t => shield p c d (arg s t)) := by
  have h := (((Rep.point.sub (Rep.const c 5)).divc (c-d)).pow 2)
  have h' := (bellRep p d).mul h
  exact ((Rep.const 1 _).sub h').pow 2

variable {n : ℕ}
theorem knotRep (m : ℕ) (i : Site n) : Rep (knotD m n) (fun s t => knot m i (arg s t)) := by
  have h := Rep.prod (Finset.univ : Finset (Barrier n)) (fun j _ =>
    (shieldRep (scale m n) (mark i) (blocked j)).pow (flat m))
  rw [Finset.card_univ,blocked_card] at h
  exact (bellRep (scale m n) (mark i)).mul h

theorem holdRep (m : ℕ) (i : Site n) : Rep (holdD m n) (fun s t => hold m i (arg s t)) :=
  ((Rep.const 1 _).sub (knotRep m i)).pow (flat m)

theorem productRep (m : ℕ) (j : Finset (Site n)) :
    Rep (restD m n) (fun s t => ∏ i ∈ j, hold m i (arg s t)) := by
  refine (Rep.prod j (fun i _ => holdRep m i)).mono ?_
  unfold restD
  gcongr
  simpa only [sites_card] using j.card_le_univ

theorem rawRep (m : ℕ) (i : Site n) : Rep (slotD m n) (fun s t => raw m i (arg s t)) :=
  (knotRep m i).mul (productRep m (Finset.univ.erase i))

theorem slotRep (m : ℕ) (i : Site n) : Rep (slotD m n) (fun s t => slot m i (arg s t)) :=
  (rawRep m i).divc (raw m i (mark i))

theorem waveRep (m n : ℕ) : Rep (restD m n) (plate m n).r := by
  have h : Rep (restD m n) (fun s t => rest m n (arg s t)) := productRep m Finset.univ
  have h' := h.flip.sub h
  simp only [arg_flip] at h'
  exact h'

theorem tokenRep {m : ℕ} (K : Wells.Board m n) (i : Site n) (h : ℝ) :
    Rep (2*m) (fun _ t => token K i h t) := by
  unfold token
  cases he : K.entry i with
  | none => exact Rep.const _ _
  | some g =>
    unfold Wells.kernel
    apply Rep.sum
    intro j hj
    have h₁ := (((Rep.const (center i) 2).sub Rep.time).divc g.c).pow j
    exact (h₁.cmul (g.Q.coeff j*h^(2*m+4-j))).mono (by have := Finset.mem_range.mp hj; omega)

theorem layersRep {m : ℕ} (K : Wells.Board m n) (h : ℝ) :
    Rep (slotD m n+2*m) (fun s t => layers K s h t) := by
  unfold layers
  exact Rep.sum Finset.univ (fun i _ => (slotRep m i).mul (tokenRep K i h))

end Thirteen.Classic.OneEven
