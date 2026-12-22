module

public import Thirteen.Word.Symbolic
public import Thirteen.Sums.Built

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Word Filter

/-- A symbolic family with identity at zero time. -/
structure Jet where
  go : Family
  sym : Sym go
  zero : ∀ x, go 0 x = x

namespace Jet
def unit : Jet := ⟨fun _ x => x, .label, fun _ => rfl⟩

def chain (P Q : Jet) : Jet :=
  ⟨fun h x => Q.go h (P.go h x), Q.sym.comp P.sym, by simp [P.zero, Q.zero]⟩

scoped infixr:75 " ▷ " => chain

variable {P Q X Y : Jet} {r s : ℕ} {f g : ℝ → ℝ}

theorem assoc (P Q X : Jet) : (P ▷ Q) ▷ X = P ▷ Q ▷ X := rfl

def Diff (P Q : Jet) (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Family, Sym a ∧ a 0 = f ∧ Near (fun h x => P.go h x - Q.go h x = h^r * a h x)

theorem diff_self (P : Jet) (r : ℕ) : Diff P P r (fun _ => 0) :=
  ⟨_, .const 0, rfl, .of_all (by simp)⟩

theorem Diff.symm (h : Diff P Q r f) : Diff Q P r (fun x => -f x) := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  refine ⟨_,ha.neg,rfl,fun x => ?_⟩
  filter_upwards [ea x] with z e
  linear_combination -e

theorem Diff.trans (h : Diff P Q r f) (k : Diff Q X r g) :
    Diff P X r (fun x => f x + g x) := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  obtain ⟨b,hb,rfl,eb⟩ := k
  refine ⟨_,ha.add hb,rfl,fun x => ?_⟩
  filter_upwards [ea x,eb x] with z e e'
  linear_combination e + e'

theorem Diff.pre (h : Diff P Q r f) (X : Jet) : Diff (X ▷ P) (X ▷ Q) r f := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  exact ⟨_,ha.comp X.sym,by simp [X.zero],ea.comp X.sym⟩

theorem Diff.post (h : Diff P Q r f) (X : Jet) : Diff (P ▷ X) (Q ▷ X) r f := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  obtain ⟨b,hb,eb,db⟩ := P.sym.shift Q.sym P.zero Q.zero X.sym ha r ea
  refine ⟨b,hb,?_,eb⟩
  funext x
  rw [db,show X.go 0 = id from funext X.zero,deriv_id,one_mul]

theorem Diff.compose (h : Diff P Q r f) (k : Diff X Y r g) :
    Diff (P ▷ X) (Q ▷ Y) r (fun x => f x + g x) :=
  (h.post X).trans (k.pre Q)

theorem Diff.raise (h : Diff P Q r (fun _ => 0)) : ∃ f, Diff P Q (r+1) f := by
  obtain ⟨a,ha,da,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := ha.peel
  refine ⟨b 0,b,hb,rfl,fun x => ?_⟩
  filter_upwards [ea x] with z e
  rw [e,eb,da,zero_add,pow_succ,mul_assoc]

theorem Diff.lower (h : Diff P Q (r+s) f) (hs : 0 < s) :
    Diff P Q r (fun _ => 0) := by
  obtain ⟨a,ha,_,ea⟩ := h
  refine ⟨_,(Sym.time.pow s).mul ha,by simp [zero_pow hs.ne'],?_⟩
  simpa only [pow_add,mul_assoc] using ea


/-- The two tails after the first block of the Thue--Morse words. -/
def tails (P Q : Jet) : ℕ → Jet × Jet
  | 0 => (unit,unit)
  | n+1 =>
    let w := tails P Q n
    (w.1 ▷ Q ▷ w.2, w.2 ▷ P ▷ w.1)

theorem Diff.cancel (h : Diff P Q r f) (n : ℕ) :
    ∃ g, Diff (P ▷ (tails P Q n).1) (Q ▷ (tails P Q n).2) (r+n) g := by
  induction n with
  | zero => exact ⟨f,h⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    have e := hg.compose hg.symm
    simp only [add_neg_cancel] at e
    exact e.raise

theorem Diff.tails (h : Diff P Q r f) (n : ℕ) :
    Diff (tails P Q (n+1)).1 (tails P Q (n+1)).2 r (fun x => - f x) := by
  induction n with
  | zero => exact h.symm
  | succ n ih =>
    obtain ⟨g,hg⟩ := h.cancel (n+1)
    have e := ih.compose (hg.symm.lower (Nat.succ_pos n))
    simp only [add_zero] at e
    exact e

def time (P : Jet) (c : ℝ) : Jet :=
  ⟨fun h x => P.go (c*h) x,
    P.sym.subst ((Sym.const c).mul Sym.time) (by simp) Sym.label, by simp [P.zero]⟩

theorem Diff.time (h : Diff P Q r f) (c : ℝ) :
    Diff (P.time c) (Q.time c) r (fun x => c^r * f x) := by
  obtain ⟨a,ha,rfl,ea⟩ := h
  have t := (Sym.const c).mul Sym.time
  refine ⟨_,(Sym.const (c^r)).mul (ha.subst t (by simp) Sym.label), by simp, fun x => ?_⟩
  filter_upwards [ea.subst t Sym.label (by simp) x] with z e
  simp only [Jet.time, mul_pow] at *
  linear_combination e

/-- Change only the first clock of the Thue--Morse cancellation word.
The two surviving cross terms are the two derivatives in the Lie bracket. -/
theorem Diff.bracket {A B : Jet} (h : Diff P Q r f) (k : Diff A B s g) :
    let w := Jet.tails (P ▷ B) (Q ▷ B) (s+1)
    Diff (P ▷ A ▷ w.1) (Q ▷ A ▷ w.2) (r+s) (Sums.lie f g) := by
  let X := (Jet.tails (P ▷ B) (Q ▷ B) (s+1)).1
  let Y := (Jet.tails (P ▷ B) (Q ▷ B) (s+1)).2
  obtain ⟨w,hw⟩ := (h.post B).cancel (s+1)
  have hp : Diff (P ▷ B ▷ X) (Q ▷ B ▷ Y) (r+s) (fun _ => 0) :=
    (show Diff _ _ ((r+s)+1) w from hw).lower (by decide)
  have ht : Diff X Y r (fun x => -f x) := (h.post B).tails s
  obtain ⟨a,ha,da,ea⟩ := h
  obtain ⟨b,hb,db,eb⟩ := k.post X
  obtain ⟨c,hc,dc,ec⟩ := ht
  obtain ⟨d,hd,dd,ed⟩ := k
  obtain ⟨e,he,de,ee⟩ := hp
  obtain ⟨u,hu,eu,du⟩ := P.sym.shift Q.sym P.zero Q.zero hb ha r ea
  obtain ⟨v,hv,ev,dv⟩ := A.sym.shift B.sym A.zero B.zero hc hd s ed
  refine ⟨_,(he.add hu).add (hv.comp Q.sym),?_,?_⟩
  · funext x
    simp only [de, Q.zero,du,dv,da,db,dc,dd,zero_add,Sums.lie]
    rw [show (fun x => -f x) = -f from rfl, deriv.neg]
    ring
  · intro x
    filter_upwards [ee x, eu x, ev.comp Q.sym x, eb.comp P.sym x, eb.comp Q.sym x,
      ec.comp (Q ▷ A).sym x, ec.comp (Q ▷ B).sym x] with z e1 e2 e3 e4 e5 e6 e7
    change (P ▷ A ▷ X).go _ _ - (Q ▷ A ▷ Y).go _ _ = _
    simp only [chain, pow_add] at *
    linear_combination e1 + z.1^s * e2 + z.1^r * e3 + e4 - e5 + e6 - e7

end Jet

end
end Thirteen.Lie
