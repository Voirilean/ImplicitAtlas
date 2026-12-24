import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.ExtensionOfScalars.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Existence.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Filtration.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.HomIndependence.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Dual.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Pairing.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Scalars.Result

/-!
# Derived models (assembly)

Pardon, A.9.12, A.9.17, §5.4 Remark 5.4.1, (5.4.1)–(5.4.2) and Definitions 4.2.7 / 5.4.2.
This file only assembles the statements proved by the sibling modules; it adds no new
mathematics.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

/-- All derived-model statements: field duality, the resolution statements, the derived
`Hom` statements, and compatibility with extension of scalars. -/
theorem derived_models_proved :
    DR.fieldDuality ∧
    ∀ (R : Type) [CommRing R],
      DR.resolutionStatements R ∧ DR.DerivedHomStatements R ∧
      (∀ (S : Type) [CommRing S] [Algebra R S],
        DR.ExtensionOfScalarsStatement R S ∧ DR.relativeScalars R S) := by
  refine ⟨(DR.Dual.dual_main ℤ).2, fun R _ => ?_⟩
  obtain ⟨hShiftK, hShiftQ, hShiftHom, hAllShifts⟩ := DR.Shifts.shifts_main R
  obtain ⟨hQis, hComparison, hComposition, hFunctoriality⟩ := DR.KProjective.kproj_main R
  obtain ⟨hIndependence, hNaturality⟩ := DR.HomIndependence.homotopy_main R
  obtain ⟨hProjection, hFreeHom⟩ := DR.Pairing.pairing_main R
  refine ⟨⟨hShiftK, hShiftQ, hShiftHom, hAllShifts, DR.Existence.modelExists_main R,
      hQis, hComparison, hComposition, hFunctoriality, DR.Bounded.bounded_main R,
      DR.Filtration.freeFiltration_main.{0} R⟩,
    ⟨hIndependence, hNaturality, (DR.Dual.dual_main R).1, hProjection, hFreeHom⟩,
    fun S _ _ => ⟨⟨DR.Scalars.scalars_main R S, DR.pushforwardExtension (R := R) S⟩,
      DR.relativeScalars_proof R S⟩⟩

end ImplicitAtlas.Full.XP
