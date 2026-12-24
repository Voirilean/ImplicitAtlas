import ImplicitAtlas.Specs.Full.HF.MFVertexHomology
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

variable {S : Type} [Ring S] {G : FA.GradedRingStr S} (C : FA.DgModule.{0,1} S G)
example : HF08VertexHomology C = ((LinearMap.ker C.d.toLinearMap) ⧸
    (LinearMap.range C.d.toLinearMap).comap (LinearMap.ker C.d.toLinearMap).subtype) := rfl
example (x : C.toGradedModule.carrier) :
    C.d.toLinearMap x ∈ LinearMap.ker C.d.toLinearMap := hfBoundaryCycle C x
end ImplicitAtlas.Full.HF
end
