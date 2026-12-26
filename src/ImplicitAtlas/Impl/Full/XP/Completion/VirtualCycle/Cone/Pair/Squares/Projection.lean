import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points

/-!
# The projection to the boundary: naturality and its value on a vertex
-/

noncomputable section

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

theorem proj_naturality (φ : VirtualCone A R h) (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (virtualAbs A R h).res K L hKL ≫ virtualProjection A R h φ L =
      virtualProjection A R h φ K ≫ (virtualBoundary A R h).res K L hKL := by
  unfold virtualProjection
  rw [← Category.assoc, φ.natural K L hKL, Category.assoc, Category.assoc]
  exact congrArg ((φ.iso K).hom ≫ ·)
    ((HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).naturality K L hKL)

theorem proj_vertex (φ : VirtualCone A R h) (I : Finset ι) (K : KSet X)
    (s : ((boundaryK A R I I).obj K).X (0 + 1)) (t : ((partialRel A R I I).obj K).X 0) :
    ((virtualProjection A R h φ K).f 0).hom (((HA.vertexIncl (absDiagram A R h K) I).f 0).hom
        (((s, t) : ((boundaryK A R I I).obj K).X (0 + 1) × ((partialRel A R I I).obj K).X 0) :
          ((partialAbs A R I I).obj K).X 0)) =
      ((HA.vertexIncl (bdDiagram A R h K) I).f (0 + 1)).hom s := by
  have e := φ.vertex I K 0 s t
  refine Eq.trans (congrArg (((HA.CompactCech.kConeProj
    (virtualBoundaryArrow A R h)).app K).f 0).hom e) ?_
  exact HA.coneProj_apply ((virtualBoundaryArrow A R h).app K) 0
    (((HA.vertexIncl (bdDiagram A R h K) I).f (0 + 1)).hom s)
    (((HA.vertexIncl (relDiagram A R h K) I).f 0).hom t)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
