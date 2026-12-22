import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι] [Fintype ι]
example (U : Finset ι → Set X) : gluingCover U ↔
    (∀ I, IsOpen (U I)) ∧ (∀ x : X, ∃ I, x ∈ U I) ∧
    (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → U I ∩ U K ⊆ U J) ∧
    (∀ I J : Finset ι, U I ∩ U J ⊆ U (I ∪ J)) := Iff.rfl
example (R : Type) [CommRing R] [T2Space X] [CompactSpace X] :
    pureComparisonClaim R X ↔ ∀ F : KComplex R X, pureK F → comparison F := Iff.rfl

end ImplicitAtlas.Full.HA
end
