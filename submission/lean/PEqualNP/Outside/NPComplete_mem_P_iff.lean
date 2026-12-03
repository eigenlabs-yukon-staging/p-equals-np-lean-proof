import PEqualNP.Library.L007
import PEqualNP.Library.L010

-- An NP-complete language is in P exactly when P = NP. One direction uses P ⊆ NP (L010) and
-- the reduction-composition collapse; the other rewrites with the class equality.
theorem PEqualNP.Outside.NPComplete_mem_P_iff : ∀ L : Language Bool,
    PEqualNP.Library.NPComplete L →
    (L ∈ PEqualNP.Library.P ↔ PEqualNP.Library.P = PEqualNP.Library.NP) := by
  rintro L ⟨hnp, hhard⟩
  constructor
  · rintro ⟨g, hg, hgc⟩
    refine Set.Subset.antisymm PEqualNP.Library.L010 ?_
    intro L' hL'
    obtain ⟨r, hr, hred⟩ := hhard L' hL'
    exact ⟨fun x => g (r x), fun x => (hred x).trans (hg (r x)),
      PEqualNP.Library.L007 _ _ _ _ _ _ _ _ _ r g hr hgc⟩
  · intro h
    rw [h]
    exact hnp
