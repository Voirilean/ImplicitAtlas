import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

example (M : GW.ClosedSymplectic E X) : HF08CappedGeometry M ↔ SphereImageStatement X ∧ FlowStatement M ∧ CoverStatement M ∧
  PeriodStatement M ∧ RecappingStatement M ∧ TriangleStatement X ∧
  (∀ n, CellsGiveSimplices M n) := Iff.rfl
example (M : GW.ClosedSymplectic E X) :
    HF08CompactTrajectoryGeometry M ↔ ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    FloerModuliCompactHausdorff σ γm γp := Iff.rfl

end ImplicitAtlas.Full.HF
end
