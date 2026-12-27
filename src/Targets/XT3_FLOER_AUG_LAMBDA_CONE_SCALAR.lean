import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open scoped TensorProduct Classical

theorem verify_XT3_FLOER_AUG_LAMBDA_CONE_SCALAR :
    ∀ {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
    {R : Type} [CommRing R] (data : AugmentationData subB R)
    {t : FlowTriple Q} (s : D.X.Strata t)
    {κ : Type} [DecidableEq κ] (pA : GA.Atlas (CornerSpace D t s) κ (cornerDim D t s))
    (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (_ : GA.CompatibleIdentification pA ℤ O e) (_ : GA.LocallyOrientable pA)
    (f : cornerIndex D subB.index t s → κ)
    (hc : ∀ I : Finset (cornerIndex D subB.index t s),
      (subB.atlas t s).atlas.charts.space I ≃ₜ pA.charts.space (I.image f))
    (_ : IsRestriction (subB.atlas t s).atlas.toPre pA.toPre f (fun x y => x = y) hc),
    GA.LocallyOrientable (closedA data t (le_refl s)) ∧
    ∃ (O' : GA.OrientationSystem
          ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩) R)
      (e' : GA.OrientationIdentification (closedA data t (le_refl s)) R O')
      (_ : GA.CompatibleIdentification (closedA data t (le_refl s)) R O' e')
      (Φ : GA.coeffSections O R ≃ₗ[R]
        ↥((orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩))
      (θ : ∀ x : ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩),
        R ⊗[ℤ] O.fiber x.val ≃ₗ[R] O'.fiber x),
      (∀ (σ : GA.coeffSections O R) x,
        valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x) (Φ σ) =
          θ x (GA.sectionValue O R x.val σ)) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : (closedA data t (le_refl s)).Regular I)
        (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val ((closedA data t (le_refl s)).base x))
        (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I) (sx : R ⊗[ℤ] O.fiber x.val)
        (w : GA.ObsLine (closedA data t (le_refl s)).lab I R) (c : GA.interiorLine (closedA data t (le_refl s)) I y R),
        IntValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y hy w c →
          (eqToHom (GA.chartLine_of_not_bd (closedA data t (le_refl s)) I y hy R)).hom (e' I x y p (θ x sx) w) = c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
        (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val ((closedA data t (le_refl s)).base x))
        (sx : R ⊗[ℤ] O.fiber x.val)
        (w : GA.ObsLine (closedA data t (le_refl s)).lab I R) (c : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R),
        BdValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y w c →
          (eqToHom (GA.chartLine_of_bd (closedA data t (le_refl s)) I y.val y.property R)).hom
            (e' I x y.val p (θ x sx) w) = c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : (closedA data t (le_refl s)).Regular I)
        (_ : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val ((closedA data t (le_refl s)).base x))
        (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I),
        ∃ w : GA.ObsLine (closedA data t (le_refl s)).lab I R, Function.Bijective (fun r : R => r • w) ∧
          ∀ sx : R ⊗[ℤ] O.fiber x.val, ∃ c, IntValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y hy w c) ∧
      (∀ x (I : Finset (cornerIndex D subB.index t s)) (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
        (_ : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val.val ((closedA data t (le_refl s)).base x)),
        ∃ w : GA.ObsLine (closedA data t (le_refl s)).lab I R, Function.Bijective (fun r : R => r • w) ∧
          ∀ sx : R ⊗[ℤ] O.fiber x.val, ∃ c, BdValue data s pA O e f (fun I => ⟨fun z => hc I z.val, (hc I).continuous.comp continuous_subtype_val⟩) x sx I y w c) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.augConeScalar

end
