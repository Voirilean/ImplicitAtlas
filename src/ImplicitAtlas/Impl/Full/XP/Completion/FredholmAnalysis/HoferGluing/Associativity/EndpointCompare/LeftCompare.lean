import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftProjectionGap
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIteratedTripleGap

/-!
# Reduction of `TripleEndpointClosenessLeftStep` (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L`)

The left-endpoint closeness estimate (Pardon arXiv:1309.2370v6, §C.13.5, pp. 197–199,
(C.13.22)–(C.13.24); Floer–Hofer [FH93], Proposition 9 and Theorem 10) is reduced to two
flat, independent sub-lemmas defined in
`ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit`:

1. `EndpointLeftProjectionGapStep` (card `XT3_FA2_HOFER_GLUE_ASSOC_COMP_L_PROJ`):
   Pythagoras in the inner product `stdAuxInnerProduct D.n ⊕ F.inner 0` for the orthogonal
   projection `Ψ₀` of `F.G 0` onto `stabilizedKernel (F.path 0).val (F.M 0).toLinearMap`:
   `‖F.leftIteratedEquiv x - Ψ₀ x‖ ≤ ‖F.G 0 x - F.leftIteratedEquiv x‖`.
2. `EndpointLeftIteratedTripleGapStep` (card `XT3_FA2_HOFER_GLUE_ASSOC_COMP_L_ITER`):
   the analytic `L²` estimate `‖F.G 0 x - F.leftIteratedEquiv x‖ ≤ 1/4 * tripleL2Norm D x`
   for all neck lengths above a threshold `M₁ ≥ R₀ + 4`.

Taking `max M₁ M₂` as the common threshold and composing the two inequalities yields
`TripleEndpointClosenessLeftStep`.
-/

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FloerGluingAssoc

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftCompare

/-- Reduction of the left-endpoint closeness estimate from the projection gap and the
iterated-versus-triple `L²` gap. -/
theorem leftCompareReduction
    (hProj : EndpointLeftProjectionGapStep)
    (hGap : EndpointLeftIteratedTripleGapStep) :
    TripleEndpointClosenessLeftStep := by
  intro T p q r s k δ D
  obtain ⟨M₁, hM₁, hgap⟩ := hProj D
  obtain ⟨M₂, hM₂, htriple⟩ := hGap D
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left M₁ M₂), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ hL'₂ hL'₁ Ψ₀ hP0 _hlow x
  have hM₁' : M₁ ≤ max M₁ M₂ := le_max_left M₁ M₂
  have hM₂' : M₂ ≤ max M₁ M₂ := le_max_right M₁ M₂
  refine le_trans
    (hgap L₁ L₂ L'₂ L'₁ gL gR F (le_trans hM₁' hL₁)
      (le_trans (add_le_add_right hM₁' L₁) hL₂)
      (le_trans hM₁' hL'₂) (le_trans (add_le_add_right hM₁' L'₂) hL'₁)
      Ψ₀ hP0 x)
    (htriple L₁ L₂ L'₂ L'₁ gL gR F (le_trans hM₂' hL₁)
      (le_trans (add_le_add_right hM₂' L₁) hL₂)
      (le_trans hM₂' hL'₂) (le_trans (add_le_add_right hM₂' L'₂) hL'₁) x)

/-- The main theorem: `TripleEndpointClosenessLeftStep` from the two flat sub-lemmas. -/
theorem proved : TripleEndpointClosenessLeftStep :=
  leftCompareReduction
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftProjectionGap.proved
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIteratedTripleGap.proved

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftCompare

end
