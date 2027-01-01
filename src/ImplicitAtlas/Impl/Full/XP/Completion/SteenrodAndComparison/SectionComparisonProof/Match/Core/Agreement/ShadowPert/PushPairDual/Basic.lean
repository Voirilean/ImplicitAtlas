import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.Closed
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.Eval

/-!
# Duality on generators for (A.9.17)

Proves `DualityOnGeneratorAt (fun d => chainSign (-(d : ℤ)))` and derives
`DualityOnGeneratorStatement` for `XT3_SHADOW_PERT_HOMOTOPY_PUSH_NERVE_PAIR_DUAL`.
-/

open ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual

/-- Explicit sign record: `DualityOnGeneratorAt` holds with `ε d = chainSign (-(d : ℤ))`. -/
theorem dualityOnGenerator_at :
    DualityOnGeneratorAt (fun d : ℕ => chainSign (-(d : ℤ))) := by
  intro X _ _ _ F S a hgen d P c hc P' hP hsec Θ hΘ
  exact ⟨bChain_closed S a d P c hc P' hP hsec,
    fun z y hyz => duality_on_bRaw S a hgen d P c hc P' hP hsec Θ hΘ z y hyz⟩

/-- Main theorem for `XT3_SHADOW_PERT_HOMOTOPY_PUSH_NERVE_PAIR_DUAL`. -/
theorem proved : DualityOnGeneratorStatement :=
  ⟨fun d : ℕ => chainSign (-(d : ℤ)), dualityOnGenerator_at⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual
end
