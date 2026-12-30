/-
Card XT3_PERT_DATA_DIRECT.
-/
import ImplicitAtlas.Specs.Full.XP.PerturbationSteps
import ImplicitAtlas.Impl.Full.SA.SectionAtlas.Finite
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic
import VirtualFundamentalClass.Impl.VirtualFundamentalClass

/-!
# Existence of perturbation data (Pardon §§5.3–5.4)

`PerturbationDataExists` assembled from results already on the main line:

1. a finite section atlas with the covering condition on the compact zero set
   (`PhaseOne.finiteRegularCover`, `PhaseOne.atlasOfRegularCover`,
   `regularCover_thickeningData`);
2. the perturbation condition of the section problem (upstream
   `VFC.virtual_fundamental_class`);
3. the matching data of Prop. 5.3.4 and Def. 5.4.2 (`SectionMatchDataAll`);
4. the kernel sign identification (`KernelSignSummary`).
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.DirectPertData

theorem proved : ImplicitAtlas.Full.XP.PerturbationDataExists := by
  intro B _ _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s _ d _
  have hc : IsCompact (VFC.zeros s) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨m, k, D, h⟩ := ImplicitAtlas.PhaseOne.finiteRegularCover s hc
  have hreg := ImplicitAtlas.Full.SA.regularCover_thickeningData s D h
  let A : ImplicitAtlas.Full.SA.SectionDataAtlas s (Fin m) :=
    ⟨ImplicitAtlas.Full.SA.thickeningData D,
      ImplicitAtlas.PhaseOne.atlasOfRegularCover s hc _ hreg⟩
  refine ⟨m, A, hreg, ?_⟩
  intro _
  have hpert : VFC.perturbations s := (VFC.virtual_fundamental_class.2 oB oE hor s).2.1
  obtain ⟨X⟩ := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.proved
    B n r E oB oE (Fin m) s A hor hc hpert
  exact ⟨X.l, X.O, X.θ, X.e, X.hst, X.hcf, X.hci,
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign.proved
      ℚ B n r E oB oE (Fin m) s A d X.l X.O X.θ X.e,
    X.h', X.I', X.hI, X.W, X.z_rel, X.z_loc, X.hV, X.hlift⟩

end ImplicitAtlas.Impl.Full.XP.Completion.DirectPertData

end
