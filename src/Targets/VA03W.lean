import ImplicitAtlas.Specs.Full.VA.WeightedIntervals

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (h : GA.UnitsAt L R) (J J' : Finset ι) :
    transitionWeight L R h J J' * (Nat.card (GA.Gamma L (J \ J')) : R) = 1 := by
  exact transitionWeight_spec L R h J J'
example (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (h : GA.UnitsAt L R) (I J K : Finset ι) (a : I ⊆ J) (b : J ⊆ K) :
    transitionWeight L R h K J * transitionWeight L R h J I = transitionWeight L R h K I := by
  exact transitionWeight_comp L R h I J K a b
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) (I J : Finset ι) (e : I ≤ J) :
    (relDiagram A R h K).obj I J e = (partialRel A R I J).obj K := by
  exact relDiagram_obj A R h K I J e
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J') (a : I ≤ I') (b : J' ≤ J) :
    (relDiagram A R h K).map e e' a b =
      transitionWeight A.lab R h J J' • (relTransfer A R I J a e' b).app K := by
  exact relDiagram_map A R h K I J I' J' e e' a b
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) (I J : Finset ι) (e : I ≤ J) :
    (absDiagram A R h K).obj I J e = (partialAbs A R I J).obj K := by
  exact absDiagram_obj A R h K I J e
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X) (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J') (a : I ≤ I') (b : J' ≤ J) :
    (absDiagram A R h K).map e e' a b =
      transitionWeight A.lab R h J J' • (absTransfer A R I J a e' b).app K := by
  exact absDiagram_map A R h K I J I' J' e e' a b

end ImplicitAtlas.Full.VA
end
