import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_sheaf_equivalence :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  SheafEquivalenceStatement R X :=
  @sheaf_equivalence

end ImplicitAtlas.Full.XP.SheafImages
