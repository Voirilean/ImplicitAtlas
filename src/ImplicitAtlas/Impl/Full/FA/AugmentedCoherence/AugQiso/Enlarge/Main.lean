import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.HomK
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.StalkCrit
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.Good
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.Transport
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.TensorQiso
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Subposet

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

theorem extendMap_quasiIso
    {Z : ImplicitAtlas.Full.FA.SemiBase.{0}} {P : ImplicitAtlas.Full.FA.Generators.{0, 0} Z}
    {D : ImplicitAtlas.Full.FA.FlowCategoryDiagram Z P}
    {A : ImplicitAtlas.Full.FA.CornerAtlas D} [∀ t, Finite (A.index t)]
    {R : Type} [CommRing R]
    (data : ImplicitAtlas.Full.FA.AugmentedFlow.AugmentationData A R)
    (t : ImplicitAtlas.Full.FA.FlowTriple P) {s u' u : D.X.Strata t}
    (hs : s ≤ u') (h : u' ≤ u) :
    ImplicitAtlas.Full.HA.isQuasiIso
      (ImplicitAtlas.Full.FA.AugmentedFlow.extendMap data t hs h) := by
  have hHOMK := @homK_virtualRel
  have hCRIT := @quasiIso_of_stalks_ring
  have hGOOD := @good_vertex_bundle
  have hTQ := @enlargeRel_quasiIso hHOMK hCRIT hGOOD
  have hV := @virtualTransport_quasiIso
  have hT := hTQ data t hs h
  have hV' := hV data t hs h
  exact isQuasiIso_comp hV' hT

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
