import ImplicitAtlas.Impl.Full.GA.OrientationDescent.NormalEdgeRegression

open ImplicitAtlas.Full.GA
open NormalEdgeRegression

noncomputable section
example : NormalModelExistence A := allModelsExist
example :
    ¬ Nonempty (PartialHomeomorph (BoundaryRegular A {()})
      (BoundaryRegular A ∅ × E A.lab ({()} \ ∅))) := noAmbientEdge
example : IsEmpty ↥middleModel.edgeSourceSet ∧ IsEmpty ↥middleModel.edgeTargetSet := middleEdgeEmpty
example : leftBoundary ∈ (boundaryModel.edgeAt (Or.inl rfl)).source ∧
      (boundaryModel.edgeAt (Or.inl rfl)) leftBoundary = (leftBoundary, 0) := actualLeftEdge
end
