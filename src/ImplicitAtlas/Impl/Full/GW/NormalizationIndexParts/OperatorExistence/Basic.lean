import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.CompactDiff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic

/-!
# Existence of the split Cauchy-Riemann operator and compactness of the difference

Proves `ImplicitAtlas.Full.GW.NodalIndex.OperatorExistence` (Pardon, arXiv:1309.2370v6,
Appendix B.4–B.5, Lemma B.5.2, (B.5.8), (B.10.5)).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

/-- Existence of a smooth connection on `B` realizing the split operator `D₀` killing `τ` away
from the divisor support, with compact difference `D - D₀`. -/
theorem proved : ImplicitAtlas.Full.GW.NodalIndex.OperatorExistence := by
  intro Γ A ι _ _ _ B hHol n d τ hSF k hk W Y _ _ _ _ _ _ RW RY D hD
  let B₀ := splitBundle B hHol hSF
  obtain ⟨D₀, hD₀, -⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.proved.1
      Γ.N A ι B₀ k hk).2.2.2.1 hk W Y RW RY
  refine ⟨D₀, ⟨splitConnection B hHol hSF, splitConnection_isSmooth B hHol hSF, hD₀, ?_⟩,
    isCompactOperator_sub B hHol hSF hk RW RY hD hD₀⟩
  exact fun K p hd a ha v => splitBundle_kills_tau B hHol hSF K p hd a ha v

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.Basic
end
