import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Flow
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Homology

/-!
# Pardon §10.8: Finite connected-component decomposition of closed symplectic manifolds

Assembles `HF08ComponentRestrictionData M H F` and exports the target theorem
`ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.proved` satisfying
`ImplicitAtlas.Full.HF.HamiltonianFloerSplit.ComponentsStep`.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

section Assembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : Full.GW.ClosedSymplectic E X) (H : Full.HF.Hamiltonian M) (F : Full.HF.Flow H)

/-- Canonical finite connected-component restriction package for `(M, H, F)`. -/
def componentRestrictionData (hreg : Full.HF.Regular F) :
    Full.HF.HF08ComponentRestrictionData M H F := by
  letI : CompactSpace X := M.compact
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : Finite (ConnectedComponents X) := finite_connectedComponents E
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite (ConnectedComponents X)
  exact
    { I := ConnectedComponents X
      indexFinite := inferInstance
      piece := Piece E
      topPiece := fun _ => inferInstance
      chartPiece := fun _ => inferInstance
      connectedPiece := fun c => piece_connected E c
      component := fun c => pieceClosedSymplectic M c
      basepoint := fun c =>
        letI : ConnectedSpace (Piece E c) := piece_connected E c
        Classical.arbitrary (Piece E c)
      decomposition := compDecomposition E
      incl := compIncl E
      incl_actual := compIncl_actual E
      connected_actual := fun c => compIncl_range E c _
      incl_smooth := fun c => compIncl_smooth c
      symp_actual := fun c p u v => pieceOmega_apply M c p u v
      ham := fun c => pieceHamiltonian M H c
      ham_actual := fun c p t => pieceHamiltonian_actual M H c p t
      flow := fun c => pieceFlow M H F c
      flow_actual := fun c t ht p => pieceFlow_actual M H F c t ht p
      regular := fun c => pieceFlow_regular M H F hreg c
      fixed := pieceFixedEquiv M H F
      fixed_actual := pieceFixedEquiv_actual M H F
      homology := fun k => pieceHomologyEquiv (E := E) k }

end Assembly

/-- Target theorem for `XT3_HF_COMPONENTS`: finite connected-component decomposition of every
closed symplectic manifold with restricted symplectic form, Hamiltonian, regular flow,
contractible fixed points, and rational singular homology. -/
theorem proved : ImplicitAtlas.Full.HF.HamiltonianFloerSplit.ComponentsStep := by
  intro _ E _ _ _ X _ _ M H F hreg
  exact ⟨componentRestrictionData M H F hreg⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
end
