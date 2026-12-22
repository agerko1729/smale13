module

public import Thirteen.Lie.Run

@[expose] public section

noncomputable section
namespace Thirteen.Lie
open scoped BigOperators
section


open Word Filter Set Topology Classic Jet

variable {Q L r n R : ℕ} {f : ℝ → ℝ}

theorem makes_of
    (atom : ∀ {q j : ℕ}, Even q → Odd j → j < q → q ≤ Q →
      Makes Q n 1 1 (Sums.mode (-3+(j:ℝ)/q)))
    (hf : Sums.Built Q r L f) : Makes Q n r L f := by
  induction hf with
  | atom he ho h hd => exact atom he ho h hd
  | zero h => exact makes_zero h
  | mono _ h ih => exact ih.mono h
  | scale _ c ih => exact ih.scale c
  | add _ _ ih jh => exact ih.add jh
  | bracket _ _ _ ih jh => exact ih.bracket jh

theorem Jet.Diff.physical {P Y : Jet} (h : Diff P Y n f) :
    ∃ a : Family, Sym a ∧ (∀ x, a 0 x = Real.exp x * f x) ∧
      Near (fun t x => Real.exp (P.go t x) - Real.exp (Y.go t x) = t^n * a t x) := by
  obtain ⟨u,hu,du,eu⟩ := h
  obtain ⟨a,ha,ea,da⟩ := P.sym.shift Y.sym P.zero Y.zero Sym.label.exp hu n eu
  exact ⟨a,ha,by simpa [du] using da,ea⟩

theorem sampled {P : Jet} (h : Run Q L n P) (X : Fin (R+1) → ℝ) :
    ∃ (w : ℝ → List Letter) (y e : Fin (R+1) → ℝ → ℝ),
      (∀ t, Fits Q L (w t)) ∧ (∀ i, Tendsto (e i) right (𝓝 0)) ∧
      ∀ᶠ t in right, ∀ i, Passes (w t) (Real.exp (X i)) (y i t) ∧
        y i t = Real.exp (P.go t (X i)) + t^n * e i t := by
  obtain ⟨w,hw,hr⟩ := h
  have hh (i : Fin (R+1)) := hr id (fun _ => X i) (fun _ => Real.exp (X i)) (X i)
    tendsto_id tendsto_const_nhds (Close.refl _ _ _)
  choose y hy e he de using hh
  exact ⟨w,y,e,hw,he,eventually_all.mpr (fun i => (hy i).and (de i))⟩


theorem Makes.samples (h : Makes Q (2*r) r L f)
    (X : Fin (R+1) → ℝ) (ha : Alternates (fun i => f (X i))) :
    ∃ U V : List Letter, U.length ≤ L ∧ V.length ≤ L ∧
      (∀ g ∈ U, g.Q.natDegree ≤ Q) ∧ (∀ g ∈ V, g.Q.natDegree ≤ Q) ∧
      ∃ A B : Fin (R+1) → ℝ,
        (∀ i, Passes U (Real.exp (X i)) (A i)) ∧
        (∀ i, Passes V (Real.exp (X i)) (B i)) ∧ Alternates (fun i => A i - B i) := by
  obtain ⟨_,p,q,hp,hq,hd⟩ := h
  obtain ⟨a,hs,h0,hf⟩ := hd.physical
  obtain ⟨w,u,e,hw,he,hu⟩ := sampled hp X
  obtain ⟨v,z,b,hv,hb,hz⟩ := sampled hq X
  let c (i : Fin (R+1)) (t : ℝ) := a t (X i) + e i t - b i t
  have ht (i : Fin (R+1)) : Tendsto (fun t : ℝ => (t,X i)) right (𝓝 (0,X i)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.prodMk continuous_const).tendsto 0)
  have heq : ∀ᶠ t in right, ∀ i, u i t - z i t = t^(2*r) * c i t := by
    apply eventually_all.mpr
    intro i
    filter_upwards [hu,hz,(ht i).eventually (hf (X i))] with t e1 e2 e3
    rw [(e1 i).2, (e2 i).2]
    dsimp only [c]
    linear_combination e3
  have hc (i : Fin (R+1)) : Tendsto (c i) right (𝓝 (Real.exp (X i)*f (X i))) := by
    simpa [h0,c] using ((((hs.cont (X i)).tendsto.comp (ht i)).add (he i)).sub (hb i))
  have halt : ∀ᶠ t in right, Alternates (fun i => c i t) := by
    apply eventually_all.mpr
    intro i
    refine ((hc i.castSucc).mul (hc i.succ)).eventually (Iio_mem_nhds (a := (0:ℝ)) ?_)
    rw [mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (by positivity) (ha i)
  obtain ⟨t,ht,hA,hB,hc,heq⟩ :=
    ((show ∀ᶠ t in right, 0 < t from self_mem_nhdsWithin).and
      (hu.and (hz.and (halt.and heq)))).exists
  refine ⟨w t,v t,(hw t).1,(hv t).1,(hw t).2,(hv t).2,
    fun i => u i t,fun i => z i t,fun i => (hA i).1,fun i => (hB i).1,?_⟩
  intro i
  simp only [heq]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (by positivity) (hc i)

end
end Thirteen.Lie
