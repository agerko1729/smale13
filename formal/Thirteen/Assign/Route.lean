module

public import Thirteen.Assign.Local
public import Thirteen.Assign.Code
public import Thirteen.Clique.Data

@[expose] public section

noncomputable section
namespace Thirteen.Assign
open scoped BigOperators
open Contraction Clique

variable {V F U : Type} [Fintype V] [Fintype F] [Fintype U]
  [DecidableEq V] [DecidableEq F] [DecidableEq U]
  {I : F → Finset V} {p : V → U} {q : F → U}
  {w : Weights U Bool}

abbrev Code (I : F → Finset V) (p : V → U) (q : F → U) (w : Weights U Bool) :=
  (i j : U) → (e : Bool) → (Packet I p q i j ↪ Nat.Partition (w i j e))

variable (C : Code I p q w)

/-- The false channel carries the bits. The true channel uses a fixed label. -/
def send (x : V → Bool) (i j : U) (e : Bool) : Nat.Partition (w i j e) :=
  C i j e (if e then fun _ => false else packet I p q x i j)

def tag (x : V → Bool) (i : U) : States w i :=
  (send C x i, fun j => send C x j i)

def test (v : (i : U) → States w i) : ℝ :=
  ∏ i, ∏ j, ∏ e, if (v i).1 j e = (v j).2 i e then 1 else 0

omit [Fintype V] [Fintype F] [Fintype U] [DecidableEq V] [DecidableEq F] [DecidableEq U] in
theorem read (A : F → (V → Bool) → ℝ)
    (ha : ∀ f x y, (∀ v ∈ I f, x v = y v) → A f x = A f y)
    (f : F) (x y : V → Bool) (he : tag C x (q f) = tag C y (q f)) :
    A f x = A f y := by
  apply ha _ _ _
  apply packet_target I p q
  intro i
  apply (C i (q f) false).injective
  exact congrArg (fun v : States w (q f) => v.2 i false) he

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] [DecidableEq U] in
theorem test_self (x : V → Bool) : test (tag C x) = 1 := by
  simp [test,tag]

omit [DecidableEq U] in
theorem agrees (v : (i : U) → States w i) (hv : test v ≠ 0)
    (i j : U) (e : Bool) : (v i).1 j e = (v j).2 i e := by
  by_contra hn
  apply hv
  unfold test
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  exact ite_eq_right hn

omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] in
theorem unique_tag (x : V → Bool) (v : (i : U) → States w i)
    (hv : test v ≠ 0) (h : ∀ i, Fits p (tag C) i (v i) (restrict p i x)) :
    v = tag C x := by
  have out (i j : U) (e : Bool) : (v i).1 j e = send C x i j e := by
    obtain ⟨y,hy,hx⟩ := h i
    rw [← hy]
    change send C y i j e = send C x i j e
    have he : packet I p q y i j = packet I p q x i j :=
      packet_source I p q y x i (fun a ha => by simpa [restrict,ha] using hx a ha) j
    rw [send,send,he]
  funext i
  apply Prod.ext
  · funext j e
    exact out i j e
  · funext j e
    exact (agrees v hv j i e).symm.trans (out j i e)

omit [DecidableEq F] in
theorem route (A : F → (V → Bool) → ℝ)
    (ha : ∀ f x y, (∀ v ∈ I f, x v = y v) → A f x = A f y)
    (c b : V → ℝ) :
    value w (table p q (tag C) A c b) = weighted V F A c b := by
  funext s
  exact assemble p q (tag C) A (read C A ha) test (test_self C) (unique_tag C) c b s

end Thirteen.Assign
