import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open scoped TensorProduct Classical

theorem verify_XT3_FLOER_AUG_LAMBDA_CONE_PIN :
    ∀ {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
    {R : Type} [CommRing R] (data : AugmentationData subB R)
    {t : FlowTriple Q} (s : D.X.Strata t) (hs : s.codim = 0)
    (coh : Coherent data t) (_ : ObsCoherent data t)
    {bdF relF : HA.ComplexOf R} (bdI : bdF ≅ shiftCx (-t.vdim) (augBd coh))
    (relI : relF ≅ shiftCx (-t.vdim) (augRel coh)) (a : bdF ⟶ relF)
    (_ : bdI.inv ≫ a ≫ relI.hom = shiftMap (augArrow coh) (-t.vdim))
    (O' : GA.OrientationSystem ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩) R)
    (e' : GA.OrientationIdentification (closedA data t (le_refl s)) R O')
    (_ : GA.CompatibleIdentification (closedA data t (le_refl s)) R O' e') (_ : GA.LocallyOrientable (closedA data t (le_refl s))),
    ∃ val0 : (CochainComplex.mappingCone a).homology (FreeResolution.cochainDegree t) ≃ₗ[R]
        ↥((orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩),
      ∀ u : GA.NormalProductLaws (closedA data t (le_refl s)) R,
      (∀ W : (HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0,
        ∃ z : (CochainComplex.mappingCone a).cycles (FreeResolution.cochainDegree t),
          ((CochainComplex.mappingCone a).iCycles (FreeResolution.cochainDegree t)).hom z =
            ((CochainComplex.mappingCone.inl a).v (FreeResolution.cochainDegree t + 1) (FreeResolution.cochainDegree t) (by omega)).hom
              (augBdEmbed coh s hs bdI (FreeResolution.cochainDegree t) rfl (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1) +
            ((CochainComplex.mappingCone.inr a).f (FreeResolution.cochainDegree t)).hom
              (augRelEmbed coh s hs relI (FreeResolution.cochainDegree t) rfl (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2) ∧
          ∀ x int bdv,
            VA.IsConeValueAt (closedA data t (le_refl s)) R (data.units t s) u W x int bdv ↔
              (∀ (I : Finset (cornerIndex D subB.index t s)) (y : (closedA data t (le_refl s)).Regular I)
                  (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val ((closedA data t (le_refl s)).base x))
                  (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I) (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
                  (c : GA.interiorLine (closedA data t (le_refl s)) I y R), int I y p hy w c →
                  (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom
                    (e' I x y p (valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
                      (val0 (((CochainComplex.mappingCone a).homologyπ (FreeResolution.cochainDegree t)).hom z))) w) = c) ∧
              (∀ (I : Finset (cornerIndex D subB.index t s)) (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
                  (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val ((closedA data t (le_refl s)).base x))
                  (w : GA.ObsLine (closedA data t (le_refl s)).lab I R) (c : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R),
                  bdv I y p w c →
                  (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property R)).hom
                    (e' I x y.val p (valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
                      (val0 (((CochainComplex.mappingCone a).homologyπ (FreeResolution.cochainDegree t)).hom z))) w) = c)) ∧
      (∀ η : (CochainComplex.mappingCone a).homology (FreeResolution.cochainDegree t),
        ∃ (W : (HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0) (z : (CochainComplex.mappingCone a).cycles (FreeResolution.cochainDegree t)),
          ((CochainComplex.mappingCone a).iCycles (FreeResolution.cochainDegree t)).hom z =
            ((CochainComplex.mappingCone.inl a).v (FreeResolution.cochainDegree t + 1) (FreeResolution.cochainDegree t) (by omega)).hom
              (augBdEmbed coh s hs bdI (FreeResolution.cochainDegree t) rfl (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1) +
            ((CochainComplex.mappingCone.inr a).f (FreeResolution.cochainDegree t)).hom
              (augRelEmbed coh s hs relI (FreeResolution.cochainDegree t) rfl (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2) ∧
          ((CochainComplex.mappingCone a).homologyπ (FreeResolution.cochainDegree t)).hom z = η) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.augConePin

end
