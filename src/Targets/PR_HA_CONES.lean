import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_cones :
  (∀ (R : Type) [CommRing R],
      SuperFlipPureTensor R ∧
      (∀ {A B : ComplexOf R} (f : A ⟶ B), cone_exact f ∧ cone_acyclic_iff f) ∧
      (∀ C : ComplexOf R, acyclic_iff_homology_isZero C) ∧
      (∀ {X : Type} [TopologicalSpace X] {F G : KComplex R X} (u : KArrow F G),
          objectwiseIso_iff_cone u)) :=
  signs_cones_proved

end ImplicitAtlas.Full.XP
