import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main

noncomputable section
open ImplicitAtlas.Full.FA CategoryTheory

theorem verify_XT3_FLOER_COEFF_REDUCE :
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R], IsEverywhereRegular A.toCornerAtlas →
    ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
      (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0),
      ∃ (c : R) (y : (ρ.obstruction.obj t).X (-1)),
        ((ρ.obstruction.obj t).XIsoOfEq
            (show FreeResolution.cochainDegree t = 0 by
              unfold FreeResolution.cochainDegree; omega)).hom.hom
          (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom (ρ.chainSystem.chain t)) -
            c • ρ.fundamentalCycle t =
          ((ρ.obstruction.obj t).d (-1) 0).hom y ∧
        twistedCoefficient ρ t = c :=
  @ImplicitAtlas.Full.FA.RegularMatrixCoefficient.starDegree_reduction

end
