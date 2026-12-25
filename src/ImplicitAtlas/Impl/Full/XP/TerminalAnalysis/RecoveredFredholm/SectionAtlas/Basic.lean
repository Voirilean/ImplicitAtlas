import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport.Basic
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

/-!
# PR_ANALYSIS_EL2-SA · SectionAtlasAnalysis: assembly

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), §B.4 (Def. B.4.1, Def. B.4.3) and Remark C.4.2.

This module is the assembly point of the `SectionAtlas` series. It pieces together
`ImplicitAtlas.Full.EL.SectionAtlasAnalysis = FullTargets ∧ Comparison` from the results
proved in the sibling modules; no new analysis is performed here.

* `SectionAtlas.FullTargets`: `LocalTargets.sectionsLocalOnTargets` (SA-LOC).
* `SectionAtlas.Comparison`: `Transport V W D E n r` is assembled from
  `SobolevSectionsLinear` (`SobolevSectionsBanach.Algebra.sectionAlgebraFacts`, PRA01-SB-ALG),
  `NormDescends` (`sobolevNorm_congr_ae`), `Descends (reframe · D · q)`
  (`ReframeTransport.reframe_descends`, SA-REP), the `Represents`/`SameSectionAE` clause
  (`ReframeTransport.reframe_transport`, SA-REP) and the uniform bound
  (`ReframeBound.reframe_bound`, SA-EST). The reverse transport `Transport W V E D n r` is
  the same assertion after `JointlySmoothFacts.jointlySmooth_swap` (SA-JSQ).
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-SA · Pardon B.4** · `SectionAtlas.FullTargets`: for a single smooth
normalized atlas, every component of every local expression of a Sobolev section is locally
Sobolev on the *whole* chart target, not merely on the core. This is exactly
`LocalTargets.sectionsLocalOnTargets` (SA-LOC) unfolded through
`IsChartSobolevLocVec := ∀ i, IsChartSobolevLoc · · · fun x => f x i`. -/
theorem fullTargets : ImplicitAtlas.Full.EL.SectionAtlas.FullTargets := by
  intro X I F _ _ _ _ _ _ P V hS n r hr s hs a i
  exact sectionsLocalOnTargets P V hS n r hr hs a i

/-- **PR_ANALYSIS_EL2-SA · Pardon B.4 / Remark C.4.2** · One direction of the comparison: for two
smooth normalized atlases with jointly smooth transitions `D`, `E`, the re-framing operator
`reframe Q D q` transports the Sobolev sections of `V` to those of `W`, respects almost
everywhere equality, represents the sections in the new frames, and obeys one uniform bound.
The components are, in the order of `Transport`:
`SobolevSectionsLinear` (`sectionAlgebraFacts`), `NormDescends` (`sobolevNorm_congr_ae`),
`Descends` (`reframe_descends`), the `Represents`/`SameSectionAE` clause (`reframe_transport`)
and the bound (`reframe_bound`). -/
theorem transport_of_jointlySmooth {X I J F : Type} [TopologicalSpace X] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F] (P : ChartSystem X I) (Q : ChartSystem X J)
    (V : BundleCocycle P F) (W : BundleCocycle Q F) (hP : SmoothNormalizedAtlas P V)
    (hQ : SmoothNormalizedAtlas Q W) (D : ChangeMatrix X I J F) (E : ChangeMatrix X J I F)
    (h : JointlySmooth V W D E) (n : ℕ) (r : ℝ≥0∞) (hr : IsSobolevExponent r) :
    Transport V W D E n r := by
  refine ⟨(sectionAlgebraFacts (S := P) (T := V) (k := n) (p := r) hr).1, ?_,
    fun q => reframe_descends P Q V W hP hQ D E h n r hr q, ?_, ?_⟩
  · intro s t hst
    exact sobolevNorm_congr_ae P hst n r
  · intro q s
    have hmem := reframe_transport P Q V W hP hQ D E h n r hr q s.property
    exact ⟨hmem.1, hmem.2.1, fun t => hmem.2.2 t t.property⟩
  · obtain ⟨C, hC, hb⟩ := reframe_bound P Q V W hP hQ D E h n r hr
    exact ⟨C, hC, fun q s => hb q s.val s.property⟩

/-- **PR_ANALYSIS_EL2-SA · Remark C.4.2** · `SectionAtlas.Comparison`: the trivializations and
the connection only matter up to commensurability, i.e. between any two smooth normalized
atlases with jointly smooth transitions the transport is bounded and preserves all the
structure, in both directions. The reverse direction is `transport_of_jointlySmooth` applied
to the swapped pair, using `JointlySmoothFacts.jointlySmooth_swap` (SA-JSQ). -/
theorem comparison : ImplicitAtlas.Full.EL.SectionAtlas.Comparison := by
  intro X I J F _ _ _ _ _ _ _ P Q V W hP hQ D E h n r hr
  exact ⟨transport_of_jointlySmooth P Q V W hP hQ D E h n r hr,
    transport_of_jointlySmooth Q P W V hQ hP E D (jointlySmooth_swap P Q V W D E h) n r hr⟩

/-- **PR_ANALYSIS_EL2-SA · Pardon B.4 / C.4.2** · `SectionAtlasAnalysis`: atlas independence
of the local Sobolev condition (`FullTargets`) and the transport estimate between any two
smooth normalized presentations (`Comparison`). -/
theorem sectionAtlasAnalysis : ImplicitAtlas.Full.EL.SectionAtlasAnalysis :=
  ⟨fullTargets, comparison⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas
