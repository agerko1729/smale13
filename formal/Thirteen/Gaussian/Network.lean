module

public import Thirteen.Gaussian.Digits
public import Thirteen.Alphabet.Blocks

@[expose] public section

noncomputable section
namespace Thirteen.Gaussian
open scoped BigOperators
section


open Graph

/-- Require a canonical representative in every register, including the intermediate layers. -/
def Legal {r : ℕ} (a : Fin r) (x : Symbols r) : Prop :=
  Checks a (row x a) (col x a) ∧ ∀ b j i, row x a b j i < modulus (r*r)

def Admissible {r : ℕ} (x : Symbols r) : Prop := ∀ a, Legal a x

def check {r : ℕ} (a : Fin r) (x : Wire r → Bool) : ℤ := by
  classical
  exact if Legal a (decode x) then 1 else 0

theorem check_local {r w : ℕ} (hw : 0 < w) (a : Fin r) (x y : Wire r → Bool)
    (h : ∀ v, (Alphabet.pack r w hw).block v ∈ Alphabet.scope w a → x v = y v) :
    check a x = check a y := by
  have hp (p : Port r) : x (portWire a p) = y (portWire a p) :=
    h _ (Finset.mem_image.mpr
      ⟨(p.1,p.2.1,p.2.2.1,p.2.2.2.1,Alphabet.quotient w p.2.2.2.2),Finset.mem_univ _,rfl⟩)
  have hr : row (decode x) a = row (decode y) a := by
    funext b j i
    exact congrArg bitval (funext fun k => hp (b,j,true,i,k))
  have hc : col (decode x) a = col (decode y) a := by
    funext b j i
    exact congrArg bitval (funext fun k => hp (b,j,false,i,k))
  unfold check Legal
  rw [hr,hc]

variable {r k : ℕ} {x y : Symbols r}

theorem Admissible.good (hx : Admissible x) : Good x := fun a => (hx a).1

theorem Admissible.small (hx : Admissible x) (b : Bool) (j : Fin 3) (i : Fin (r*r)) :
    x b j i < modulus (r*r) := by
  obtain ⟨a,v,rfl⟩ := merge_surj i
  exact (hx a).2 _ _ _

theorem Admissible.input (hx : Admissible x) (i : Fin (r*r)) : x false 0 i < 2^(r*r) := by
  obtain ⟨a,v,rfl⟩ := merge_surj i
  exact (hx a).1.input v

theorem Admissible.pad (hx : Admissible x) : padded (x false 0) := by
  intro i
  obtain ⟨a,v,rfl⟩ := merge_surj i
  exact (hx a).1.support v

theorem Admissible.first (hx : Admissible x) (b : Bool) (a i : Fin r) :
    castVec (x b 1) (merge a i) = pass (root (r*r)) (castVec (x b 0)) a i :=
  (hx a).1.first b i

theorem Admissible.second (hx : Admissible x) (hm : r*r = 2^(k+1)) (b : Bool) (a i : Fin r) :
    castVec (x b 2) (merge a i) =
      fourier (root (r*r)) (castVec (x b 0)) (merge a i) := by
  rw [radix _ (root_full hm)]
  simp_rw [← hx.first]
  exact (hx a).1.second b i

theorem Admissible.output (hx : Admissible x) (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r) :
    x true 0 = square (x false 0) := by
  apply recover_square hm hm' _ _ hx.pad hx.input (hx.small true 0)
  intro i
  obtain ⟨a,v,rfl⟩ := merge_surj i
  rw [← hx.second hm, ← hx.second hm]
  exact (hx a).1.pointwise v

theorem Admissible.unique (hx : Admissible x) (hy : Admissible y)
    (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (h : eval (2^(r*r)) (x false 0) = eval (2^(r*r)) (y false 0)) : x = y := by
  have he : x false 0 = y false 0 := eval_unique _ _ hx.input hy.input h
  have he' (b : Bool) : x b 0 = y b 0 := by
    cases b
    · exact he
    · rw [hx.output hm hm', hy.output hm hm', he]
  funext b j i
  have e : castVec (x b j) i = castVec (y b j) i := by
    obtain ⟨a,v,rfl⟩ := merge_surj i
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl
    · rw [he']
    · rw [hx.first, hy.first, he']
    · rw [hx.second hm, hy.second hm, he']
  simpa only [castVec, ZMod.val_natCast_of_lt (hx.small b j i),
    ZMod.val_natCast_of_lt (hy.small b j i)] using congrArg ZMod.val e

theorem symbols_exist {r k : ℕ} (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r)
    (t : ℕ) (ht : t < 2^((r*r)*((r*r)/2))) :
    ∃ x : Symbols r, Admissible x ∧
      eval (2^(r*r)) (x false 0) = t := by
  obtain ⟨y, hy, hp, he⟩ := padded_digits ht
  let sides (b : Bool) : Fin (r*r) → ℕ := if b then square y else y
  have hs (b : Bool) (i : Fin (r*r)) : sides b i < modulus (r*r) := by
    cases b
    · have he' : 2^(r*r) ≤ 2^(3*(r*r)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le (hy i) (by unfold modulus; omega)
    · exact square_lt hm' y hy i
  let x : Symbols r := fun b => stages (sides b)
  refine ⟨x, ?_, ?_⟩
  · intro a
    refine ⟨?_,fun b j i => stages_small _ (hs b) j _⟩
    constructor
    · simpa [row, x, sides] using (fun i : Fin r => hy (merge a i))
    · simpa [row, x, sides] using (fun i : Fin r => hp (merge a i))
    · simpa [row, x] using (fun i : Fin r => hs true (merge a i))
    · intro b i
      simp only [row, x, stages_one, stages_zero]
      rfl
    · intro b i
      simp only [row, col, x, stages_one, stages_two]
      exact radix _ (root_full hm) _ _ _
    · intro i
      simp only [row, x, stages_two]
      exact transform_square y hp (merge a i)
  · simpa [x, sides] using he



abbrev number {r : ℕ} (x : Wire r → Bool) := total (place false) x
abbrev limit (r : ℕ) := 2^((r*r)*((r*r)/2))
abbrev Accepted (r : ℕ) := {x : Wire r → Bool // Admissible (decode x)}

theorem number_small (hm : r*r = 2^(k+1)) (x : Accepted r) : number x.1 < limit r := by
  have he : r*r % 2 = 0 := by rw [hm,pow_succ,Nat.mul_mod_left]
  rw [number,total_place,limit,pow_mul 2 (r*r)]
  exact eval_small (k := (r*r)/2) (by positivity) _ x.2.input (fun i hi => x.2.pad i (by omega))

def encoding (hm : r*r = 2^(k+1)) (hm' : 4 ≤ r*r) : Accepted r ≃ Fin (limit r) :=
  Equiv.ofBijective (fun x => ⟨number x.1,number_small hm x⟩) (by
    constructor
    · intro x y he
      apply Subtype.ext
      apply decode_unique
      apply x.2.unique y.2 hm hm'
      simpa only [number,total_place] using congrArg Fin.val he
    · intro t
      obtain ⟨y,hy,ht⟩ := symbols_exist hm hm' t.val t.isLt
      obtain ⟨x,hx⟩ := decode_exists y (fun b j i => (hy.small b j i).trans_le (modulus_small _))
      exact ⟨⟨x,hx.symm ▸ hy⟩, Fin.ext (by simp only [number,total_place,hx,ht])⟩)

end
end Thirteen.Gaussian
