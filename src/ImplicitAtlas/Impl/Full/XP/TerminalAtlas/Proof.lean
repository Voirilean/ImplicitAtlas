import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Result
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset
import ImplicitAtlas.Impl.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening.RegularCover
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic

/-!
# Atlas geometry, the section theorem and the orientation line (Pardon §§3–4.1, 5.1, 5.3)

The sink of the atlas group: thickenings of an actual section give an implicit atlas
(Def. 5.3.1 and Def. 3.1.1), the finite group, footprint, boundary, restriction, shrinking and
orientation statements of §§3–4.1 hold for every atlas, and every atlas on a compact space has a
finite covering subatlas and a virtual orientation sheaf (Def. 5.1.1, Def. 4.1.2–4.1.3).
-/

noncomputable section

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.GA

/-- Every section with compact zero set has a regular cover by thickenings, hence an implicit
atlas. -/
theorem sectionTheorem_proved : PhaseOne.SectionTheorem := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s hs
  obtain ⟨m, k, D, h⟩ := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening.regularCover_exists s hs
  exact ⟨m, k, D, h, PhaseOne.atlasOfRegularCover s hs D h⟩

/-- All conclusions of Pardon §3 and §4.1 on the geometry of implicit atlases. -/
theorem atlasGeometry_proved : AtlasGeometry := by
  refine ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.labelsGeometry,
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry.footprintGeometry, ?_, ?_, ?_⟩
  · intro ι _ X _ _ _ d A
    exact ⟨boundaryRestrictionValid A, finiteSubatlasExists A, finiteSubatlasUnion A,
      restrictionIffSubatlas A, ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking.shrinkValid ι X d A⟩
  · intro ι _ X _ _ _ d A R _
    exact ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.orientationUniqueIsomorphism ι X d A R,
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.boundaryOrientationExists ι X d A R⟩
  · intro ι _ X _ _ _ d A R _ h O Obd e he eb heb
    exact Impl.BoundaryRestriction.relativeBoundaryExact A h O Obd e he eb heb

/-- Finite covering subatlases and the virtual orientation sheaf exist for every atlas. -/
theorem atlasAndLine_proved : atlasAndLine := by
  intro X _ _ _ ι _ d A
  exact ⟨finiteSubatlasExists A, fun R _ =>
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists ι X d A R⟩

/-- The three statements of the atlas group. -/
theorem atlas_proved : PhaseOne.SectionTheorem ∧ GA.AtlasGeometry ∧ atlasAndLine :=
  ⟨sectionTheorem_proved, atlasGeometry_proved, atlasAndLine_proved⟩

end ImplicitAtlas.Full.XP

end
