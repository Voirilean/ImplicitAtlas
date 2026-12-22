import ImplicitAtlas.Specs.Full.VA.VirtualExtension

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (u : GA.UnitsAt (A.restrict S g).lab R) (K : KSet X) (I : Finset ↥S) :
    HA.tensorMap (HA.vertexIncl (relDiagram (A.restrict S g) R u K) I) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      extendVirtualRel A R h S g u K =
      adjoinRel A R S g I I (Finset.Subset.refl I) K ≫ HA.vertexIncl (relDiagram A R h K) (GA.upSet S I) := by
  exact extendVirtualRel_vertex A R h S g u K I
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (u : GA.UnitsAt (A.restrict S g).lab R) (K : KSet X) (I : Finset ↥S) :
    HA.tensorMap (HA.vertexIncl (absDiagram (A.restrict S g) R u K) I) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      extendVirtualAbs A R h S g u K =
      adjoinAbs A R S g I I (Finset.Subset.refl I) K ≫ HA.vertexIncl (absDiagram A R h K) (GA.upSet S I) := by
  exact extendVirtualAbs_vertex A R h S g u K I
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (u : GA.UnitsAt (A.restrict S g).lab R) (K : KSet X) :
    HA.tensorMap ((virtualIncl (A.restrict S g) R u).app K) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ))) ≫
      extendVirtualAbs A R h S g u K =
      extendVirtualRel A R h S g u K ≫ (virtualIncl A R h).app K := by
  exact extendVirtual_incl A R h S g u K

end ImplicitAtlas.Full.VA
end
