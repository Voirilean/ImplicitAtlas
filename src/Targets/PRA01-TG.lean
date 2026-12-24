import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.TangentGeometryExp.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.ExpSections


/-- Tangent geometry of embedded constraint submanifolds and the local converse for the
exponential map (Pardon B.1.5, C.3 p. 171). -/
theorem verify_PRA01_TG :
    (∀ (ι : Type) [Fintype ι] (r : ℕ) (κ : Type) [Fintype κ] (D : Set (ι → ℝ)) (x : ι → ℝ),
      TrueTangentSpaceIsKernel r κ D x) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : ExpTransportData ι), SmoothExpTransport E →
      LocalGeodesicConverse E :=
  ImplicitAtlas.Full.EL.Impl.TangentGeometryExp.tangentCone_kernel_and_localGeodesicConverse
