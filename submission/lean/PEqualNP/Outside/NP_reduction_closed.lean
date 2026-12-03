import PEqualNP.Library.L017

-- NP is closed downward under the pinned polynomial-time many-one reductions: the verifier of
-- the reduced language runs the reduction on the first component and then the original
-- verifier, with the witness bound composed with the output-length bound of the reduction.
theorem PEqualNP.Outside.NP_reduction_closed : ∀ L₁ L₂ : Language Bool,
    PEqualNP.Library.PolyTimeReducible L₁ L₂ → L₂ ∈ PEqualNP.Library.NP →
    L₁ ∈ PEqualNP.Library.NP :=
  PEqualNP.Library.L017
