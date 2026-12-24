import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_dr_models :
  DR.fieldDuality ∧
  ∀ (R : Type) [CommRing R],
    DR.resolutionStatements R ∧ DR.DerivedHomStatements R ∧
    (∀ (S : Type) [CommRing S] [Algebra R S],
      DR.ExtensionOfScalarsStatement R S ∧ DR.relativeScalars R S) :=
  derived_models_proved

end ImplicitAtlas.Full.XP
