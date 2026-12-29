import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open AugmentedFlow

/-- Pardon (7.3.6), (7.3.8)–(7.3.10). A single product atlas input supports
both naturality squares and the comparison by the section pushforward. -/
theorem prodData
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R)
    (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    {T U V : FlowTriple P} (d : ProdDatum T U V) :
    Nonempty (ResolutionPinning.ProdData data coh oc pc d) := by
  obtain ⟨pin⟩ := ProdInput.productInput_nonempty data d
  obtain ⟨hp, ho⟩ := ProdNatural.productNatural data d pin
  have shuffle := XP.diagram_ez_commutes_proved R (D.X.Strata U) (D.X.Strata V)
  have ez := shuffle (relDiag (coh U)) (relDiag (coh V))
  have ezObs := shuffle (obsDiag (oc U)) (obsDiag (oc V))
  exact ⟨⟨pin, hp, ho, ez, ezObs,
    ProdSStar.sStarProd data coh oc pc d pin hp ho ez ezObs⟩⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence
