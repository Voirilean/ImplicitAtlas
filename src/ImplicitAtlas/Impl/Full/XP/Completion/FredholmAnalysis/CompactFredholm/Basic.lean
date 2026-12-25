import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Impl.Full.EL.NormalizedElliptic.NodalSubspace
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Proof

/-!
# Compact normalization elliptic theory and Fredholm stability (Pardon, B.5.2)

Assembly of the analysis of the compact normalization: the infrastructure (compatibility, Banach
models, point values, bounded extension), global elliptic regularity, the Fredholm property of the
extension and of its restriction to the nodal subspace, and the three stability statements.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic

theorem proved :
    CompactNormalizationAnalysis ∧ CompactPerturbationStable ∧
      FiniteDimensionalExtensionStable ∧ ClosedFiniteCodimRestrictionStable := by
  refine ⟨?_, Stability.proved.1, Stability.proved.2.1, Stability.proved.2.2⟩
  intro Surf A ι _ _ _ B k hk
  obtain ⟨h1, h2, h3, h4⟩ := Normalization.normalizationInfrastructure Surf A ι B k hk
  refine ⟨h1, h2, h3, h4, Regularity.proved Surf A ι B k, ?_⟩
  intro _ W Y _ _ _ _ _ _ RW RY D hD
  have hs := SemiFredholm.proved Surf A ι B k hk W Y RW RY D hD
  have hc := Cokernel.proved Surf A ι B k hk W Y RW RY D hD
  have hF : fredholmCondition D := ⟨hs.1, hs.2, hc⟩
  refine ⟨hF, fun I J _ _ n q T evP evM evQ _ _ _ => ?_⟩
  have hL := nodalSubspaceClosedFiniteCodim n evP evM evQ T
  refine ⟨geometric_node_matching RW.sec n q _ _ _ T, hL, ?_⟩
  exact (Stability.proved.2.2 W Y D (continuousNodalSubspace n evP evM evQ T) hL.1 hL.2 hF).1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm

end
