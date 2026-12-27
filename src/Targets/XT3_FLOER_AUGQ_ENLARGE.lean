import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Enlarge
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow

theorem verify_XT3_FLOER_AUGQ_ENLARGE :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R) (t : FlowTriple P) {s u' u : D.X.Strata t}
    (hs : s ≤ u') (h : u' ≤ u), HA.isQuasiIso (extendMap data t hs h) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.extendMap_quasiIso

end
