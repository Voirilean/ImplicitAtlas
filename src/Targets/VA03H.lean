import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) :
    (virtualRel A R h).obj K = HA.totalDiagram (relDiagram A R h K) := by
  exact virtualRel_obj A R h K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) :
    (virtualAbs A R h).obj K = HA.totalDiagram (absDiagram A R h K) := by
  exact virtualAbs_obj A R h K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) (I : Finset ι) :
    HA.vertexIncl (relDiagram A R h K) I ≫ (virtualIncl A R h).app K =
      (partialIncl A R I I).app K ≫ HA.vertexIncl (absDiagram A R h K) I := by
  exact virtualIncl_vertex A R h K I

end ImplicitAtlas.Full.VA
end
