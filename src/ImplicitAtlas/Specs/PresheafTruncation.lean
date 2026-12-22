import ImplicitAtlas.Specs.CoefficientMap

/-!
# The nonnegative truncation in the second arrow of Pardon (A.5.3)

For a single complex the coefficient map used in Proposition A.5.4 is
defined before any vanishing or purity hypotheses enter the comparison.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] (F : KPresheaf X)

/-- Apply canonical truncation at zero to each compact set. Degree zero
is taken modulo coboundaries, so every restriction descends to it. -/
def truncPresheaf : KPresheaf X where
  obj K := (F.obj K).truncGE 0
  res K L h := CochainComplex.truncGEMap (F.res K L h) 0
  res_id K := by
    dsimp only
    rw [F.res_id]
    exact HomologicalComplex.truncGEMap_id (F.obj K) (ComplexShape.embeddingUpIntGE 0)
  res_comp K L M h g := by
    dsimp only
    rw [← F.res_comp K L M h g]
    exact (HomologicalComplex.truncGEMap_comp (F.res K L h) (F.res L M g)
      (ComplexShape.embeddingUpIntGE 0)).symm

/-- The coefficient morphism inducing the second arrow in (A.5.3)
for a single complex, natural in compact subsets. -/
def truncProjection : KMap F (truncPresheaf F) where
  app K := (F.obj K).πTruncGE 0
  naturality K L h := (CochainComplex.πTruncGE_naturality (F.res K L h) 0).symm

end ImplicitAtlas
end
