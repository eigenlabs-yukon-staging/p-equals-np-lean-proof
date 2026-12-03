import PEqualNP.Library.L007

-- The collapse bridge: if any NP-hard language (under the pinned Karp reductions) is decided in
-- polynomial time, then every NP language is. For L' in NP take its reduction r to L and the
-- decider g of L; the composite g (r x) decides L' and is polynomial-time by composition of
-- pinned Turing.FinTM2 machines (L007).
theorem PEqualNP.Outside.NPHard_mem_P_collapse : ∀ L : Language Bool,
    PEqualNP.Library.NPHard L → L ∈ PEqualNP.Library.P →
    PEqualNP.Library.NP ⊆ PEqualNP.Library.P := by
  rintro L hhard ⟨g, hg, hgc⟩ L' hL'
  obtain ⟨r, hr, hred⟩ := hhard L' hL'
  exact ⟨fun x => g (r x), fun x => (hred x).trans (hg (r x)),
    PEqualNP.Library.L007 _ _ _ _ _ _ _ _ _ r g hr hgc⟩
