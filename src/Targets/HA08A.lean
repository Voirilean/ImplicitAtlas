import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R] {X S : Type} [TopologicalSpace X] [PartialOrder S] [Fintype S]

/-- Lemma A.8.1: the objectwise homotopy colimit of a homotopy diagram of homotopy K-sheaves
is a homotopy K-sheaf. -/
example (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S] :
    HocolimHomotopyKStatement R X S ↔
      ∀ F : KDiagram R X S, homKDiagram F → homK (totalKDiagram F) := Iff.rfl

/-- The totalization is assembled objectwise from the A.7.2 total complexes. -/
example (F : KDiagram R X S) (K : KSet X) : (totalKDiagram F).obj K = totalDiagram (diagramAt F K) := rfl

/-- Restriction maps are the A.7.2 total maps of the diagram maps induced by restriction. -/
example (F : KDiagram R X S) {K L : KSet X} (h : L.1 ⊆ K.1) :
    (totalKDiagram F).res K L h = totalMap (diagramHomAt F h) := rfl

/-- The vertex inclusions are objectwise the A.7.2 vertex inclusions. -/
example (F : KDiagram R X S) (s : S) (K : KSet X) :
    (vertexInclK F s).app K = vertexIncl (diagramAt F K) s := rfl

example (F : KDiagram R X S) :
    homKDiagram F ↔ ∀ a b : S, ∀ h : a ≤ b, homK (F.obj a b h) := Iff.rfl

example (F : KDiagram R X S) :
    pureKDiagram F ↔ ∀ a b : S, ∀ h : a ≤ b, pureK (F.obj a b h) := Iff.rfl

end ImplicitAtlas.Full.HA
end
