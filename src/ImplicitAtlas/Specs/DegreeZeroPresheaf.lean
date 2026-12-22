import ImplicitAtlas.Specs.KPresheaf

open CategoryTheory

namespace ImplicitAtlas

/-- The coefficient presheaf of Pardon (A.5.1), placed in degree zero as
in Definition A.4.10. Purity is only needed for the subsequent sheaf
and comparison theorems. -/
noncomputable def degreeZeroPresheaf {X : Type} [TopologicalSpace X]
    (F : KPresheaf X) : KPresheaf X where
  obj K := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj ((F.obj K).homology 0)
  res K L h := (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
    (HomologicalComplex.homologyMap (F.res K L h) 0)
  res_id K := by
    simp only [F.res_id, HomologicalComplex.homologyMap_id]
    exact (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) (0 : ℤ)).map_id _
  res_comp K L M h g := by
    rw [← Functor.map_comp, ← HomologicalComplex.homologyMap_comp, F.res_comp]

end ImplicitAtlas
