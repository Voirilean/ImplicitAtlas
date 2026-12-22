import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.TwistedPartial
import ImplicitAtlas.Specs.Full.VA.VirtualTotal

noncomputable section
namespace ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (K : KSet X)
example (J J' : Finset ι) :
    transitionWeight A.lab R h J J' * (Nat.card (GA.Gamma A.lab (J \ J')) : R) = 1 :=
  transitionWeight_spec A.lab R h J J'
example (I J : Finset ι) (e : I ≤ J) :
    (relDiagram A R h K).obj I J e = (partialRel A R I J).obj K :=
  relDiagram_obj A R h K I J e
example (I J : Finset ι) (e : I ≤ J) :
    (absDiagram A R h K).obj I J e = (partialAbs A R I J).obj K :=
  absDiagram_obj A R h K I J e
example : (virtualRel A R h).obj K = HA.totalDiagram (relDiagram A R h K) :=
  virtualRel_obj A R h K
example : (virtualAbs A R h).obj K = HA.totalDiagram (absDiagram A R h K) :=
  virtualAbs_obj A R h K

end ImplicitAtlas.Full.VA
end
