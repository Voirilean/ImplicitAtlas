import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Proof

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_drm_assembly :
    DR.fieldDuality ∧
    ∀ (R : Type) [CommRing R],
      DR.resolutionStatements R ∧ DR.DerivedHomStatements R ∧
      (∀ (S : Type) [CommRing S] [Algebra R S],
        DR.ExtensionOfScalarsStatement R S ∧ DR.relativeScalars R S) :=
  derived_models_proved

end ImplicitAtlas.Full.XP