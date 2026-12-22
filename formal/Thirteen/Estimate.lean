module

public import Thirteen.Target
public import Thirteen.Clique.Result
public import Thirteen.Universal.Isolation

@[expose] public section
noncomputable section
namespace Smale13

/-- The partition argument, with the same orbit and isolation definitions
as in the statement of the qualitative answer. -/
theorem estimates : Quantitative := by
  constructor
  · intro d hd
    obtain ⟨x,hx,hl,hu⟩ := Thirteen.Clique.bound_degree (by decide : 1 ≤ 40)
      (by decide : 34 ≤ 40) hd
    constructor
    · obtain ⟨N,hN,V,hV,C,hC,h,_⟩ := Thirteen.Robust.grid_bound x hx d hl
      have hh : rate d 41 < (N:ℝ) := hu.trans_lt (by exact_mod_cast hN)
      exact ⟨V,hV,N,hh,C,hC,fun i => ⟨(h i).1.1, Thirteen.Universal.planar_isolation (h i)⟩⟩
    · obtain ⟨N,hN,f,hm,hf,h0,h1,hZ,C,hC,h,_⟩ := Thirteen.Classic.grid_bound x hx d hl
      have hh : rate d 41 < (N:ℝ) := hu.trans_lt (by exact_mod_cast hN)
      exact ⟨f,hm,hf,h0,h1,hZ,N,hh,C,hC,
        fun i => ⟨(h i).1.1, Thirteen.Universal.lienard_isolation (h i)⟩⟩
  · intro d hd ho
    obtain ⟨x,hx,hl,hu⟩ := Thirteen.Clique.bound_degree (by decide : 1 ≤ 46)
      (by decide : 46 ≤ 46) hd
    obtain ⟨N,hN,f,hm,hf,h0,h1,hQ,hZ,C,hC,h,_⟩ :=
      Thirteen.Classic.OneEven.grid_bound x hx d hl ho
    have hh : rate d 53 < (N:ℝ) := hu.trans_lt (by exact_mod_cast hN)
    exact ⟨f,hm,hf,h0,h1,hZ,hQ,N,hh,C,hC,
      fun i => ⟨(h i).1.1, Thirteen.Universal.lienard_isolation (h i)⟩⟩

#print axioms estimates

end Smale13
