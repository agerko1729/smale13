module

public import Thirteen.Questions
public import Thirteen.Plane.Result
public import Thirteen.Sums.Classical

@[expose] public section

noncomputable section
namespace Thirteen.Smale

/-- No universal exponent bounds the limit-cycle count in terms of the
maximum degree of the two components of the field. -/
theorem general : ¬ GeneralBound := by
  rintro ⟨q,h⟩
  obtain ⟨d,_,hs⟩ := Thirteen.negative_answer 1 q
  obtain ⟨n,hn,V,hd,γ,hi,hγ⟩ := hs d le_rfl
  have hc (i : Fin n) : LimitCycle V (Set.range (γ i)) := by
    obtain ⟨hode,hne,hper,U,hu,hsub,hiso⟩ := hγ i
    refine ⟨⟨γ i,hode,hne,hper,rfl⟩,U,hu,hsub,?_⟩
    rintro D ⟨z,hz,hzn,hzp,rfl⟩ hD
    exact hiso z hz hzn hzp hD
  have hb := h V n _ hi hc
  rw [hd,hd,max_self] at hb
  exact not_lt_of_ge hb (by simpa using hn)

/-- No universal exponent exists in the monic odd-degree Liénard case either. -/
theorem lienard : ¬ LienardBound := by
  rintro ⟨q,h⟩
  obtain ⟨k,_,hs⟩ := Classic.negative_answer 1 q
  obtain ⟨n,hn,f,hm,hd,h0,C,hi,hf⟩ := hs (2*k+1) (by omega) ⟨k,rfl⟩
  have hb := h k f n C hd hm h0 hi hf
  rw [hd] at hb
  exact not_lt_of_ge hb (by simpa using hn)

end Thirteen.Smale
