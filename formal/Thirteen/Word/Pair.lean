module

public import Thirteen.Word.Approx

@[expose] public section

noncomputable section
namespace Thirteen.Word

open Filter
open scoped Topology

/-- A composition in execution order. -/
def chain (f g : Family) : Family := fun h x => g h (f h x)

/-- A reversible family of maps and a stage bound for both directions. -/
structure Pair (L : ℕ) (u v : Family) : Prop where
  symU : Sym u
  symV : Sym v
  zeroU : ∀ x, u 0 x = x
  zeroV : ∀ x, v 0 x = x
  vu : Near (fun h x => v h (u h x) = x)
  uv : Near (fun h x => u h (v h x) = x)
  appU : Approx L u
  appV : Approx L v

variable {L M : ℕ} {u v p q : Family}

theorem Pair.mono (hu : Pair L u v) (h : L ≤ M) : Pair M u v :=
  ⟨hu.symU, hu.symV, hu.zeroU, hu.zeroV, hu.vu, hu.uv, hu.appU.mono h, hu.appV.mono h⟩

theorem Pair.rev (hu : Pair L u v) : Pair L v u :=
  ⟨hu.symV, hu.symU, hu.zeroV, hu.zeroU, hu.uv, hu.vu, hu.appV, hu.appU⟩

theorem Pair.compose (hu : Pair L u v) (hp : Pair M p q) :
    Pair (L+M) (chain u p) (chain q v) := by
  refine ⟨hp.symU.comp hu.symU, hu.symV.comp hp.symV,
    by simp [chain, hu.zeroU, hp.zeroU], by simp [chain, hu.zeroV, hp.zeroV],
    ?_, ?_, hu.appU.then hp.appU hu.symU, ?_⟩
  · intro x
    filter_upwards [hp.vu.comp hu.symU x, hu.vu x] with a ea eb
    simp only [chain, ea, eb]
  · intro x
    filter_upwards [hu.uv.comp hp.symV x, hp.uv x] with a ea eb
    simp only [chain, ea, eb]
  · rw [Nat.add_comm]
    exact hp.appV.then hu.appV hp.symV

theorem Pair.changeTime (hu : Pair L u v) {θ : ℝ → ℝ}
    (ht : Sym (fun h _ => θ h)) (h0 : θ 0 = 0) :
    Pair L (fun h x => u (θ h) x) (fun h x => v (θ h) x) :=
  ⟨hu.symU.subst ht (fun _ => h0) Sym.label,
   hu.symV.subst ht (fun _ => h0) Sym.label,
   by simp [h0, hu.zeroU], by simp [h0, hu.zeroV],
   hu.vu.subst ht Sym.label (fun _ => h0),
   hu.uv.subst ht Sym.label (fun _ => h0),
   hu.appU.changeTime ht h0, hu.appV.changeTime ht h0⟩

/-- The displacement has an exact local factor with specified leading value. -/
def Lead (k : ℕ) (u : Family) (f : ℝ → ℝ) : Prop :=
  ∃ a : Family, Sym a ∧ a 0 = f ∧ Near (fun h x => u h x - x = h^k * a h x)

variable {k l : ℕ} {f g : ℝ → ℝ}

theorem Lead.power (hf : Lead k u f) (hl : 0 < l) :
    Lead (l*k) (fun h x => u (h^l) x) f := by
  obtain ⟨a, ha, a0, ea⟩ := hf
  have ht := Sym.time.pow l
  have h0 (x : ℝ) : (fun h _ : ℝ => h^l) 0 x = 0 := zero_pow hl.ne'
  refine ⟨_, ha.subst ht h0 Sym.label, ?_, ?_⟩
  · simpa [zero_pow hl.ne'] using a0
  · simpa only [pow_mul] using ea.subst ht Sym.label h0

theorem Lead.compose (hf : Lead k u f) (hg : Lead k p g) (hu : Pair L u v) :
    Lead k (chain u p) (fun x => f x + g x) := by
  obtain ⟨a, ha, a0, ea⟩ := hf
  obtain ⟨b, hb, b0, eb⟩ := hg
  refine ⟨_, ha.add (hb.comp hu.symU), by simp [a0, b0, hu.zeroU], ?_⟩
  intro x
  filter_upwards [ea x, eb.comp hu.symU x] with z xa xb
  unfold chain
  linear_combination xa + xb

def bracket (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * deriv g x - g x * deriv f x

theorem Lead.bracket (hf : Lead k u f) (hg : Lead l p g)
    (hu : Pair L u v) (hp : Pair M p q) :
    Lead (k+l) (chain (chain u p) (chain v q)) (Word.bracket f g) := by
  obtain ⟨a, ha, a0, ea⟩ := hf
  obtain ⟨b, hb, b0, eb⟩ := hg
  obtain ⟨s, hs, es, ds⟩ :=
    hu.symU.shift Sym.label hu.zeroU (fun _ => rfl) hb ha k ea
  obtain ⟨t, ht, et, dt⟩ :=
    hp.symU.shift Sym.label hp.zeroU (fun _ => rfl) ha hb l eb
  have e : Near (fun h x => chain u p h x - chain p u h x =
      h^(k+l) * (s h x - t h x)) := by
    intro x
    filter_upwards [ea x, eb x, eb.comp hu.symU x, ea.comp hp.symU x, es x, et x]
      with z e1 e2 e3 e4 e5 e6
    unfold chain
    rw [pow_add]
    linear_combination e1 - e2 + e3 - e4 + z.1^l * e5 - z.1^k * e6
  have A := hu.compose hp
  have B := hp.compose hu
  obtain ⟨w, hw, ew, dw⟩ :=
    A.symU.shift B.symU A.zeroU B.zeroU B.symV (hs.sub ht) (k+l) e
  refine ⟨w, hw, ?_, ?_⟩
  · have hv : chain v q 0 = id := funext B.zeroV
    funext x
    rw [dw, hv, deriv_id, one_mul]
    rw [ds, dt, a0, b0]
    unfold Word.bracket
    ring
  · intro x
    filter_upwards [ew x, B.vu x] with z ez hz
    rw [hz] at ez
    exact ez

/-- A leading coefficient with cost L. -/
def Builds (L : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (u v : Family) (k : ℕ), Pair L u v ∧ 0 < k ∧ Lead k u f

theorem Builds.mono (hf : Builds L f) (h : L ≤ M) : Builds M f := by
  obtain ⟨u, v, k, a, b, c⟩ := hf
  exact ⟨u, v, k, a.mono h, b, c⟩

theorem builds_zero : Builds 0 (fun _ => 0) :=
  ⟨_, _, 1, ⟨.label, .label, fun _ => rfl, fun _ => rfl,
    Near.of_all (fun _ _ => rfl), Near.of_all (fun _ _ => rfl), approx_id, approx_id⟩,
    by decide, ⟨_, .const 0, rfl, Near.of_all (by simp)⟩⟩

theorem Builds.add (hf : Builds L f) (hg : Builds M g) :
    Builds (L+M) (fun x => f x + g x) := by
  obtain ⟨u, v, k, hu, hk, eu⟩ := hf
  obtain ⟨p, q, l, hp, hl, ep⟩ := hg
  have ha := hu.changeTime (θ := fun h => h^l) (Sym.time.pow l) (zero_pow hl.ne')
  have hb := hp.changeTime (θ := fun h => h^k) (Sym.time.pow k) (zero_pow hk.ne')
  have ez := ep.power hk
  rw [Nat.mul_comm k l] at ez
  exact ⟨_, _, l*k, ha.compose hb, Nat.mul_pos hl hk, (eu.power hl).compose ez ha⟩

theorem Builds.bracket (hf : Builds L f) (hg : Builds M g) :
    Builds (2*(L+M)) (Word.bracket f g) := by
  obtain ⟨u, v, k, hu, hk, eu⟩ := hf
  obtain ⟨p, q, l, hp, hl, ep⟩ := hg
  have hw := (hu.compose hp).compose (hu.rev.compose hp.rev)
  exact ⟨_, _, k+l, hw.mono (by omega), by omega, eu.bracket ep hu hp⟩

end Thirteen.Word
