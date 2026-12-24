import Mathlib
import ImplicitAtlas.Impl.PhaseOne.Sections.FiniteCover.Result

/-!
# Finite regular covers for the sections atlas (Pardon, Definition 5.3.1 and 3.1.1 (x))

For a smooth section `s` of a smooth vector bundle over a boundaryless manifold with compact zero
set, finitely many thickening data already satisfy the covering axiom (x) of Definition 3.1.1.
This is the compactness input of the terminal implicit atlas on `s⁻¹(0)`; the construction is the
one in `ImplicitAtlas.PhaseOne.finiteRegularCover` (inverse frames of finitely many
trivializations as the local bundle maps).
-/

open Bundle
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening

/-- A smooth section with compact zero set admits a thickening by finitely many obstruction
spaces which is a regular cover of its zero set. -/
theorem regularCover_exists
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (hs : IsCompact (VFC.zeros s)) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (D : ImplicitAtlas.Thickening n r E k),
      ImplicitAtlas.regularCover s D :=
  ImplicitAtlas.PhaseOne.finiteRegularCover s hs

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionThickening
