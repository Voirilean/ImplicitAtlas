import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count.Main

noncomputable section
open ImplicitAtlas.Full.FA CategoryTheory

theorem verify_XT3_FLOER_COEFF_COUNT :
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (hfin : ZeroVirtualDimensionFinite E),
    IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
      ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
        (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0),
        ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t →
        ∀ (c : R) (y : (ρ.obstruction.obj t).X (-1)),
          ((ρ.obstruction.obj t).XIsoOfEq
              (show FreeResolution.cochainDegree t = 0 by
                unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) - c • ρ.fundamentalCycle t =
            ((ρ.obstruction.obj t).d (-1) 0).hom y →
          c = (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) :=
  @ImplicitAtlas.Full.FA.RegularMatrixCoefficient.starDegree_eq_count

end
