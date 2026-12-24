import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL


/-- Pardon (B.1.7): the transverse intersection point depends `C^ℓ` on the parameter
(parametrized implicit function theorem). -/
theorem verify_PRA01_IF : ParametricImplicitIntersection :=
  ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.parametricImplicitIntersection
