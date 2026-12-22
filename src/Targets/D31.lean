import ImplicitAtlas.Specs.DegreeZeroPresheaf

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] (F : KPresheaf X)

theorem verify_d31_obj (K : KSet X) :
    (degreeZeroPresheaf F).obj K =
      (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj ((F.obj K).homology 0) := rfl
theorem verify_d31_res (K L : KSet X) (h : L.val ⊆ K.val) :
    (degreeZeroPresheaf F).res K L h = (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
      (HomologicalComplex.homologyMap (F.res K L h) 0) := rfl

end ImplicitAtlas
end
