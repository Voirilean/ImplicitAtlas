import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open scoped TensorProduct Classical

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open ImplicitAtlas.Full.FA in
theorem augConePinned :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (bdArrow : bdF ⟶ relF),
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    ∀ (t : FlowTriple P) (h : F.X.Supp t),
      ∃ val : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
        Function.Bijective val ∧
        ResolutionPinning.ConePinned data
            (FModule.Strata.top F.X t h)
            (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
            (ω.O t (FModule.Strata.top F.X t h))
            (ω.isOrientation t (FModule.Strata.top F.X t h))
            (Resolution.incIdx e t (FModule.Strata.top F.X t h))
            (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
              (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
            (bdArrow.app t) (FreeResolution.cochainDegree t)
            (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
              (FreeResolution.cochainDegree t) rfl)
            (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
              (FreeResolution.cochainDegree t) rfl)
            val ∧
        ∀ val' : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
          ResolutionPinning.ConePinned data
              (FModule.Strata.top F.X t h)
              (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
              (ω.O t (FModule.Strata.top F.X t h))
              (ω.isOrientation t (FModule.Strata.top F.X t h))
              (Resolution.incIdx e t (FModule.Strata.top F.X t h))
              (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
                (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
              (bdArrow.app t) (FreeResolution.cochainDegree t)
              (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
                ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
                (FreeResolution.cochainDegree t) rfl)
              (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
                ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
                (FreeResolution.cochainDegree t) rfl)
              val' →
          val' = val := by
  intro Z P H _ F Atl B _ ω subB _ e hc hrestr _ R _ data _ _ _ _ coh oc _ relF relIso bdF bdIso
    bdArrow harrow t h
  have hs : (FModule.Strata.top F.X t h).codim = 0 :=
    (FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl
  obtain ⟨hlo', O', e', he', Φ, θ, hΦ, hint, hbd, hgi, hgb⟩ :=
    augConeScalar data (FModule.Strata.top F.X t h) (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
      (ω.O t (FModule.Strata.top F.X t h)) (ω.isOrientation t (FModule.Strata.top F.X t h))
      (ω.orientationCompatible t (FModule.Strata.top F.X t h))
      (ω.locallyOrientable t (FModule.Strata.top F.X t h))
      (Resolution.incIdx e t (FModule.Strata.top F.X t h))
      (hc t (FModule.Strata.top F.X t h)) (hrestr t (FModule.Strata.top F.X t h))
  obtain ⟨val0, hpin⟩ :=
    augConePin data (FModule.Strata.top F.X t h) hs (coh t) (oc t) (bdIso t) (relIso t) (bdArrow.app t)
      (harrow t) O' e' he' hlo'
  have u : GA.NormalProductLaws (closedA data t (le_refl (FModule.Strata.top F.X t h))) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _ _ _
  obtain ⟨hW, hsurj⟩ := hpin u
  have key : ∀ (x : ↥(closedStratum
        (subB.atlas t (FModule.Strata.top F.X t h)).baseStrata
        ⟨FModule.Strata.top F.X t h, le_refl _⟩)) (η),
      valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x) (val0 η) =
        θ x (GA.sectionValue (ω.O t (FModule.Strata.top F.X t h)) R x.val
          ((val0.trans Φ.symm) η)) := by
    intro x η
    rw [← hΦ]
    exact congrArg _ (Φ.apply_symm_apply (val0 η)).symm
  refine ⟨(val0.trans Φ.symm).toLinearMap, (val0.trans Φ.symm).bijective, ⟨u, fun W => ?_⟩,
    fun val' hval' => ?_⟩
  · obtain ⟨z, hz, hiff⟩ := hW W
    refine ⟨z, hz, fun x => (hiff x _ _).2 ⟨fun I y p hy w c hv => ?_, fun I y p w c hv => ?_⟩⟩
    · rw [key]
      exact hint x I y p hy _ w c hv
    · rw [key]
      exact hbd x I y p _ w c hv
  · obtain ⟨u', hval'⟩ := hval'
    refine LinearMap.ext fun η => ?_
    obtain ⟨W, z, hz, rfl⟩ := hsurj η
    obtain ⟨z', hz', hv⟩ := hval' W
    obtain ⟨z'', hz'', hiff⟩ := hW W
    have inj : Function.Injective ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
        (FreeResolution.cochainDegree t)).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    obtain rfl : z' = z := inj (hz'.trans hz.symm)
    obtain rfl : z'' = z' := inj (hz''.trans hz.symm)
    refine GA.coeffSections_ext _ _ (fun x0 => ?_)
    let x : ↥(closedStratum (subB.atlas t (FModule.Strata.top F.X t h)).baseStrata
        ⟨FModule.Strata.top F.X t h, le_refl _⟩) :=
      ⟨x0, ((subB.atlas t (FModule.Strata.top F.X t h)).baseStrata.level x0).2⟩
    have hx := (hiff x _ _).1 (hv x)
    refine (θ x).injective ?_
    change _ = θ x (GA.sectionValue _ R x.val ((val0.trans Φ.symm) _))
    rw [← key]
    obtain ⟨I, y, hy, p⟩ := (closedA data t (le_refl (FModule.Strata.top F.X t h))).covering x
    by_cases hb : y ∈ (closedA data t (le_refl (FModule.Strata.top F.X t h))).charts.bd I
    · obtain ⟨w, hw, hex⟩ := hgb x I ⟨⟨y, hy⟩, hb⟩ p
      obtain ⟨c, hcv⟩ := hex (GA.sectionValue (ω.O t (FModule.Strata.top F.X t h)) R x.val
        (val' (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
          (FreeResolution.cochainDegree t)).hom z'')))
      have h1 := hbd x I ⟨⟨y, hy⟩, hb⟩ p _ w c hcv
      have h2 := hx.2 I ⟨⟨y, hy⟩, hb⟩ p w c hcv
      have heq := (ConcreteCategory.bijective_of_isIso (eqToHom (GA.chartLine_of_bd
        (closedA data t (le_refl (FModule.Strata.top F.X t h))) I ⟨y, hy⟩ hb R))).1
        (h1.trans h2.symm)
      refine (e' I x ⟨y, hy⟩ p).injective (LinearMap.ext fun w' => ?_)
      obtain ⟨r, rfl⟩ := hw.2 w'
      simp only [map_smul]
      exact congrArg _ heq
    · obtain ⟨w, hw, hex⟩ := hgi x I ⟨y, hy⟩ p hb
      obtain ⟨c, hcv⟩ := hex (GA.sectionValue (ω.O t (FModule.Strata.top F.X t h)) R x.val
        (val' (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
          (FreeResolution.cochainDegree t)).hom z'')))
      have h1 := hint x I ⟨y, hy⟩ p hb _ w c hcv
      have h2 := hx.1 I ⟨y, hy⟩ p hb w c hcv
      have heq := (ConcreteCategory.bijective_of_isIso (eqToHom (GA.chartLine_of_not_bd
        (closedA data t (le_refl (FModule.Strata.top F.X t h))) I ⟨y, hy⟩ hb R))).1
        (h1.trans h2.symm)
      refine (e' I x ⟨y, hy⟩ p).injective (LinearMap.ext fun w' => ?_)
      obtain ⟨r, rfl⟩ := hw.2 w'
      simp only [map_smul]
      exact congrArg _ heq

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
