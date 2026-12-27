import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ConeQiso
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.Value
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

/-!
# Local pinning of the top cone homology of the augmented diagrams

`H^{-vdim}(cone a) ≃ Γ(X; o_X)`, compatibly with the local description (4.3.1) of every degree
zero cycle of the top virtual cone.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open scoped TensorProduct Classical

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open AugConePin

/-- Shifting a commuting square and composing with the identifications. -/
theorem shift_square {R : Type} [CommRing R] {B B' C C' F G : HA.ComplexOf R} {n : ℤ}
    (b : B ⟶ B') (r : C ⟶ C') (v : B ⟶ C) (g : B' ⟶ C') (bI : F ≅ shiftCx n B')
    (rI : G ≅ shiftCx n C') (a : F ⟶ G) (h1 : bI.inv ≫ a = shiftMap g n ≫ rI.inv)
    (h2 : b ≫ g = v ≫ r) :
    (shiftMap b n ≫ bI.inv) ≫ a = shiftMap v n ≫ shiftMap r n ≫ rI.inv := by
  rw [Category.assoc, h1, ← Category.assoc, ← shiftMap_comp, h2, shiftMap_comp, Category.assoc]

/-- The class map of an objectwise identification, as an equivalence. -/
def classEquiv {R X : Type} [CommRing R] [TopologicalSpace X] {F G : HA.KComplex R X}
    (i : ∀ K : KSet X, F.obj K ≅ G.obj K) (K : KSet X) :
    (G.obj K).homology 0 ≃ₗ[R] (F.obj K).homology 0 :=
  LinearEquiv.ofBijective (gClass i K)
    ⟨Function.LeftInverse.injective
        (g := fun z => HomologicalComplex.homologyMap (i K).hom 0 z) (gClass_inv i K),
      Function.RightInverse.surjective
        (g := fun z => HomologicalComplex.homologyMap (i K).hom 0 z) (gClass_cancel i K)⟩

-- the statement is large; elaborating it takes most of this budget
set_option maxHeartbeats 1500000 in
theorem augConePin :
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
          ((CochainComplex.mappingCone a).homologyπ (FreeResolution.cochainDegree t)).hom z = η) := by
  intro Y Q D subB _ R _ data t s hs coh oc bdF relF bdI relI a ha O' e' he hlo
  have hq := (quasiIso data t coh oc).1 s hs
  let θ : shiftCx (-t.vdim)
        ((VA.virtualBd (closedA data t (le_refl s)) R (data.units t s)).obj
          ⟨Set.univ, isCompact_univ⟩) ⟶ bdF :=
    shiftMap (bdTop coh s hs) (-t.vdim) ≫ bdI.inv
  let σ : shiftCx (-t.vdim)
        ((VA.virtualRel (closedA data t (le_refl s)) R (data.units t s)).obj
          ⟨Set.univ, isCompact_univ⟩) ⟶ relF :=
    shiftMap (relTop coh s hs) (-t.vdim) ≫ relI.inv
  have hθ : HA.isQuasiIso θ :=
    isQuasiIso_comp' (isQuasiIso_shiftMap _ _ hq.2) (isQuasiIso_of_isIso' bdI.inv)
  have hσ : HA.isQuasiIso σ :=
    isQuasiIso_comp' (isQuasiIso_shiftMap _ _ hq.1) (isQuasiIso_of_isIso' relI.inv)
  have h1 : bdI.inv ≫ a = shiftMap (augArrow coh) (-t.vdim) ≫ relI.inv :=
    (Iso.eq_comp_inv relI).2 ((Category.assoc _ _ _).trans ha)
  have hsq : θ ≫ a = shiftMap ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
      (data.units t s)).app ⟨Set.univ, isCompact_univ⟩) (-t.vdim) ≫ σ :=
    shift_square (bdTop coh s hs) (relTop coh s hs) _ (augArrow coh) bdI relI a h1
      (augmented_square coh s hs)
  obtain ⟨e1, hW1, hW2⟩ := cone_equiv (-t.vdim) _ a θ σ hsq hθ hσ
  have hθ1 : ∀ x, θ1 (-t.vdim) θ x =
      augBdEmbed coh s hs bdI (FreeResolution.cochainDegree t) rfl x := fun x =>
    congrArg (bdI.inv.f (-t.vdim + 1)) (castE_map (bdTop coh s hs) _ x)
  have hσ0 : ∀ y, σ0 (-t.vdim) σ y =
      augRelEmbed coh s hs relI (FreeResolution.cochainDegree t) rfl y := fun y =>
    congrArg (relI.inv.f (-t.vdim)) (castE_map (relTop coh s hs) _ y)
  have u0 : GA.NormalProductLaws (closedA data t (le_refl s)) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _ _ R
  obtain ⟨-, hex⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
    (closedA data t (le_refl s)) R (data.units t s) O' hlo u0 e' he
  obtain ⟨ja, hja, -⟩ := hex
  have φ := LongExact.cone_data (closedA data t (le_refl s)) R (data.units t s)
  let iso0 := classEquiv φ.iso ⟨Set.univ, isCompact_univ⟩
  let zeq := LinearEquiv.ofBijective
    (zerothMap ja ⟨Set.univ, isCompact_univ⟩).hom (hja.1 ⟨Set.univ, isCompact_univ⟩)
  let val0 := e1.trans (iso0.trans zeq)
  refine ⟨val0, fun u => ⟨fun W => ?_, fun η => ?_⟩⟩
  · obtain ⟨z, hz, he1⟩ := hW1 W
    refine ⟨z, ?_, fun x int bdv => ?_⟩
    · refine hz.trans ?_
      exact congr_arg₂ (fun p q => (CochainComplex.mappingCone.inl a).v (-t.vdim + 1)
          (-t.vdim) (by omega) p + (CochainComplex.mappingCone.inr a).f (-t.vdim) q)
        (hθ1 _) (hσ0 _)
    · have hv : val0 ((CochainComplex.mappingCone a).homologyπ (-t.vdim) z) =
          coneSection (closedA data t (le_refl s)) R (data.units t s) φ O' ja W := by
        change zerothMap ja ⟨Set.univ, isCompact_univ⟩
          (absClass (closedA data t (le_refl s)) R (data.units t s) φ
            ⟨Set.univ, isCompact_univ⟩ (e1 ((CochainComplex.mappingCone a).homologyπ
              (-t.vdim) z))) = _
        rw [he1]
        rfl
      have key := isConeValueAt_iff (closedA data t (le_refl s)) R (data.units t s) φ O' u e'
        ja W he hlo hja x int bdv
      rw [← hv] at key
      exact key
  · obtain ⟨W, z, hz, hπ⟩ := hW2 η
    refine ⟨W, z, ?_, hπ⟩
    refine hz.trans ?_
    exact congr_arg₂ (fun p q => (CochainComplex.mappingCone.inl a).v (-t.vdim + 1)
        (-t.vdim) (by omega) p + (CochainComplex.mappingCone.inr a).f (-t.vdim) q)
      (hθ1 _) (hσ0 _)

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
