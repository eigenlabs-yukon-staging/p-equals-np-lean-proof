import PEqualNP.Library.L007
import PEqualNP.Library.Machines.FilterMap

-- P is contained in NP under the pinned definitions. Given a polynomial-time decider f for L,
-- the verifier relation is the set of pairs whose first component lies in L; it is decided by
-- erasing the witness symbols (a filterMap machine on the pair encoding) and then running f.
-- The polynomial witness bound is the zero polynomial: the empty witness always suffices.
theorem PEqualNP.Outside.P_subset_NP : PEqualNP.Library.P ⊆ PEqualNP.Library.NP := by
  rintro L ⟨f, hf, hc⟩
  refine ⟨{p | p.1 ∈ L}, 0, ⟨fun p => f p.1, fun p => hf p.1, ?_⟩, fun x => ?_⟩
  · refine PEqualNP.Library.L007 _ _ _ _ _ _ _ _ _ (fun p : List Bool × List Bool => p.1) f ?_ hc
    refine PEqualNP.Library.Machines.filterMap_polyTime _ _ _
      (fun s : Bool ⊕ Bool => Sum.elim some (fun _ => none) s) ?_
    rintro ⟨x, w⟩
    simp [PEqualNP.Library.encodePair, List.filterMap_append, List.filterMap_map]
  · exact ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩
