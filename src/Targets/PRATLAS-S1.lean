import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening.RegularCover

open Bundle
open scoped Manifold ContDiff

theorem verify_pratlas_s1 :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
        [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
        {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
        [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
        [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
        (s : VFC.Sec n r E), IsCompact (VFC.zeros s) →
        ∃ (m : ℕ) (k : Fin m → ℕ) (D : ImplicitAtlas.Thickening n r E k), ImplicitAtlas.regularCover s D
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening.regularCover_exists
