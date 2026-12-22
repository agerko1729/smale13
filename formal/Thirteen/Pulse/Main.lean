module

public import Thirteen.Pulse.Slot

@[expose] public section

noncomputable section
namespace Thirteen.Pulse

open Set Filter
open scoped Topology

variable {L : ℕ} {F : Forcing L} {T : ℝ} {u : ℝ → ℝ}

theorem half_arc (hT : 0 ≤ T) (h : Arc F.speed u (2*T)) : Arc F.speed u T :=
  fun t ht => h t ⟨ht.1, by linarith [ht.2]⟩

theorem shifted_arc (hT : 0 ≤ T) (hp : F.omega*T = Real.pi) (h : Arc F.speed u (2*T)) :
    Arc F.speed (fun t => u (T+t)) T := by
  intro t ht
  have hm : T+t ∈ Icc 0 (2*T) := by constructor <;> linarith [ht.1, ht.2]
  have he := (h _ hm).comp t ((hasDerivAt_id t).const_add T)
  rw [mul_one, speed_periodic F hp] at he
  exact he

/-- The second pass increases the displacement in its existing direction. -/
theorem both_signs (hT : 0 ≤ T) (hp : F.omega*T = Real.pi)
    (h : Arc F.speed u (2*T)) :
    (0 < u T - u 0 → 0 < u (2*T) - u 0) ∧
    (u T - u 0 < 0 → u (2*T) - u 0 < 0) := by
  have ha := half_arc hT h
  have hb := shifted_arc hT hp h
  have hc := speed_smooth F
  constructor
  · intro hh
    have hz : u 0 < u (T+0) := by simpa using sub_pos.mp hh
    have he := ha.ordered hb hc hz T ⟨hT, le_rfl⟩
    rw [two_mul]
    exact sub_pos.mpr ((sub_pos.mp hh).trans he)
  · intro hh
    have hz : u (T+0) < u 0 := by simpa using sub_neg.mp hh
    have he := hb.ordered ha hc hz T ⟨hT, le_rfl⟩
    rw [two_mul]
    exact sub_neg.mpr (he.trans (sub_neg.mp hh))

theorem from_half {R : ℕ} {X : Fin (R+1) → ℝ} (hT : 0 < T) (hp : F.omega*T = Real.pi)
    {g : ℝ → ℝ → ℝ} (h0 : ∀ s, g s 0 = s) (hg : ∀ s, Arc F.speed (g s) (2*T))
    (ha : Alternates (fun i => g (X i) T - X i)) : F.Traces X := by
  have ht : 0 ≤ 2*T := by positivity
  have mono (t) (h : t ∈ Icc 0 (2*T)) : StrictMono (fun s => g s t) := by
    intro x y hxy
    exact (hg x).ordered (hg y) (speed_smooth F) (by simpa [h0] using hxy) t h
  let z := X (Fin.last R)
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) (hg z).cont
  refine ⟨2*T, g z v + 1, g, by positivity, by rw [mul_left_comm, hp], ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨h0 s, fun t h => ⟨?_, hg s t h⟩⟩
    exact (((mono t h).monotone hs.2).trans (hv h)).trans_lt (lt_add_one _)
  · exact (mono _ ⟨ht, le_rfl⟩).strictMonoOn _
  · have he (i : Fin (R+1)) := both_signs hT.le hp (hg (X i))
    simp only [h0] at he
    intro i
    rcases mul_neg_iff.mp (ha i) with h | h
    · exact mul_neg_of_pos_of_neg ((he _).1 h.1) ((he _).2 h.2)
    · exact mul_neg_of_neg_of_pos ((he _).2 h.1) ((he _).1 h.2)

end Thirteen.Pulse

namespace Thirteen

open Filter Set Pulse
open scoped Topology

/-- Embed alternating scalar flights into the angular forcing of one full turn. -/
theorem realize_pulses {R : ℕ} (w : List Stage) (hw : 0 < w.length)
    (X Y : Fin (R+1) → ℝ) (_hx : StrictMono X) (hf : ∀ i, Flights w (X i) (Y i))
    (ha : Alternates (fun i => Y i - X i)) :
    ∃ F : Forcing w.length, F.Traces X := by
  have hl : 0 < (w.length : ℝ) := by exact_mod_cast hw
  have h (n : ℕ) (s : ℝ) :
      ∃ u, u 0 = s ∧ Arc (schedule w hw n).speed u (2*w.length) := by
    obtain ⟨B,hB⟩ := speed_bound (schedule w hw n)
    exact exists_arc (speed_smooth _) hB (by positivity) _
  choose g hg he using h
  have ht (i : Fin (R+1)) :
      Tendsto (fun n => g n (X i) w.length - X i) atTop (𝓝 (Y i-X i)) :=
    (pass_limit w hw (fun n => g n (X i)) (fun n => half_arc hl.le (he _ _)) (hf i)
      (fun n => hg _ _)).sub_const _
  have he' : ∀ᶠ n in atTop, Alternates (fun i => g n (X i) w.length - X i) := by
    apply eventually_all.mpr
    intro i
    exact ((ht i.castSucc).mul (ht i.succ)).eventually_lt_const (ha i)
  obtain ⟨n,hn⟩ := he'.exists
  exact ⟨schedule w hw n, from_half hl (freq_half hw) (hg n) (he n) hn⟩

#print axioms realize_pulses

end Thirteen
