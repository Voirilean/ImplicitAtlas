import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Basic

/-!
# Munkres fitting theorem: assembly of the chart simplex cover triangulation

This module is the top-level entry point of the Munkres fitting assembly.  Given a finite chart
simplex cover `C : LocalSimplexCover B n` of a compact smooth `n`-manifold `B` (Hausdorff,
second countable and nonempty), it produces a finite triangulation `Tri B`.

The proof is the finite induction of `Glue.Main.Fit.Assembly.of_steps`: refine `C` to a normal
cover (`Glue.Normal.proved`), and add the chart simplices one at a time, each step combining
thick subdivision, PL pushout, linearization (secant approximation) and gluing.  After finitely
many steps the resulting piecewise linear map is a continuous bijection from a compact finite
simplex complex onto the Hausdorff space `B`, hence a homeomorphism, which yields `Tri B`.
-/

open scoped Manifold ContDiff Topology TensorProduct

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main

/-- Munkres' fitting theorem (Munkres, *Elementary Differential Topology*, Theorems 10.4 and
10.6; cf. Whitehead 1940): a compact smooth manifold carrying a finite cover by chart affine
simplices admits a finite triangulation. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      LocalSimplexCover B n → Nonempty (Tri B) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.proved

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main
