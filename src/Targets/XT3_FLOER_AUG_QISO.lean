import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_QISO :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P)
    (coh : AugmentedFlow.Coherent data t) (oc : AugmentedFlow.ObsCoherent data t),
    AugmentedFlow.AugmentedQuasiIsoStatement coh ∧
    ∀ (s : D.X.Strata t), s.codim = 0 →
      HA.isQuasiIso (HA.vertexIncl (AugmentedFlow.obsDiag oc) s) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.quasiIso

end
