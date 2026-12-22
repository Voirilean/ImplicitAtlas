import ImplicitAtlas.Specs.DegreeZeroInclusion

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F : KPresheaf X)

theorem verify_d35_cycles (K : KSet X) :
    (F.obj K).homologyπ 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
      ((degreeZeroInclusion F).app K).f 0 =
    (F.obj K).iCycles 0 ≫ ((truncProjection F).app K).f 0 := degreeZeroInclusion_cycles F K

end ImplicitAtlas
end
