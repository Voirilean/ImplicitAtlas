import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberOrdinaryStages
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCompactStages

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_finiteFiber_compact_stage_rep : ∀ [T2Space X] (F : OpenModule R X) (p : ℕ) (a : CompactCechAmbient F p),
    a ∈ compactCechZ F p →
    ∃ (K : KSet X) (V : OpenCechCover X) (z : CechCochains (supportedModule F K) V p),
      z ∈ cechCocycles (supportedModule F K) V p ∧
      a - finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p := by
  exact finiteFiber_compact_stage_rep

theorem verify_finiteFiber_compact_stage_zero : ∀ [T2Space X] (F : OpenModule R X) (p : ℕ)
    (K : KSet X) (V : OpenCechCover X) (z : CechCochains (supportedModule F K) V p),
    z ∈ cechCocycles (supportedModule F K) V p →
    (finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p ↔
      ∃ (L : KSet X) (h : K ≤ L) (W : OpenCechCover X) (r : CoverRefinement V W),
        cechMap (supportedMono F h) r p z ∈ cechCoboundaries (supportedModule F L) W p) := by
  exact finiteFiber_compact_stage_zero
end ImplicitAtlas.Full.XP.SheafImages
