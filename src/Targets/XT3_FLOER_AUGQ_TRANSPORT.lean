import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.Transport

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_TRANSPORT :
  ∀ {Z : ImplicitAtlas.Full.FA.SemiBase.{0}} {P : ImplicitAtlas.Full.FA.Generators.{0, 0} Z}
    {D : ImplicitAtlas.Full.FA.FlowCategoryDiagram Z P}
    {A : ImplicitAtlas.Full.FA.CornerAtlas D} [∀ t, Finite (A.index t)]
    {R : Type} [CommRing R]
    (data : ImplicitAtlas.Full.FA.AugmentedFlow.AugmentationData A R)
    (t : ImplicitAtlas.Full.FA.FlowTriple P) {s u' u : D.X.Strata t}
    (hs : s ≤ u') (h : u' ≤ u),
    ImplicitAtlas.Full.HA.isQuasiIso
      (ImplicitAtlas.Full.FA.AugmentedFlow.virtualTransport
        (ImplicitAtlas.Full.FA.AugmentedFlow.restrMap data t hs h) R
        (data.units t u) (fun a => data.units t u' a.val)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.virtualTransport_quasiIso

end
