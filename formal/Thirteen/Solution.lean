module

public import Thirteen.Target
public import Thirteen.Robust.Main
public import Thirteen.Sums.Bounds
public import Thirteen.Universal.Isolation

@[expose] public section
noncomputable section

theorem Smale13.outgrows_powers : Smale13.Result := by
  intro A q
  obtain ⟨a, ha, hs⟩ := Thirteen.Robust.negative_answer A q
  obtain ⟨b, _, ht⟩ := Thirteen.Classic.integer_negative_answer A q
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro d hd
  constructor
  · obtain ⟨N, hN, V, hV, C, hC, h, _⟩ := hs d ((le_max_left _ _).trans hd)
    exact ⟨V, hV, N, hN, C, hC,
      fun i => ⟨(h i).1.1, Thirteen.Universal.planar_isolation (h i)⟩⟩
  · obtain ⟨N, hN, f, hm, hf, h0, h1, hZ, C, hC, h, _⟩ := ht d ((le_max_right _ _).trans hd)
    exact ⟨f, hm, hf, h0, h1, hZ, N, hN, C, hC,
      fun i => ⟨(h i).1.1, Thirteen.Universal.lienard_isolation (h i)⟩⟩

#print axioms Smale13.outgrows_powers
