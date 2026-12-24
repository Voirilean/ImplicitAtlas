import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_finiteFiber_partition_alt : ∀ (F : OpenModule R X) (hF : OpenSheafCondition F)
    {V W : OpenCechCover X} (r : CoverRefinement V W) (hr : IsFiniteCechPartition r) (p : ℕ),
    (∀ c ∈ cechAlt F V p, cechMap (𝟙 F.diagram) r p c ∈ cechAlt F W p) ∧
    (∀ c d : CechCochains F V p, cechMap (𝟙 F.diagram) r p c =
      cechMap (𝟙 F.diagram) r p d → c = d) ∧
    ∀ d ∈ cechAlt F W p, ∃ c ∈ cechAlt F V p, cechMap (𝟙 F.diagram) r p c = d := by
  exact finiteFiber_partition_alt

theorem verify_finiteFiber_supported_sheaf : ∀ [T2Space X] (F : OpenModule R X) (hF : OpenSheafCondition F) (K : KSet X),
    OpenSheafCondition (supportedModule F K) := by
  exact finiteFiber_supported_sheaf
end ImplicitAtlas.Full.XP.SheafImages
