import Mathlib
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Pair.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Puncture.Basic

/-!
# The local homology `H₂(ℝ², ℝ² ∖ 0; ℚ)` is spanned by the reference triangle

The pair boundary map (Hatcher §2.1, p. 117) identifies relative two-cycle classes with
one-cycle classes of the punctured plane; the Mayer–Vietoris computation shows that the latter
form a line spanned by the boundary of the reference triangle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

/-- The reference triangle is a basis of the point-relative second homology of the plane. -/
theorem euclidean_point_rank :
    VFC.cycleOver {0} rankReferenceChain ∧
      ∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
        ∃! a : ℚ, VFC.sameOver {0} (a • rankReferenceChain) z := by
  obtain ⟨c₀, -, hcyc, hbc, huniq⟩ := puncture_triangle_basis
  obtain ⟨hex, hsame, hsmul⟩ := plane_relative_boundary
  refine ⟨hcyc, fun z hz => ?_⟩
  obtain ⟨c, hc, -⟩ := hex z hz
  obtain ⟨a, ha, hau⟩ := huniq c
  have hs := hsmul rankReferenceChain c₀ hcyc hbc
  have key : ∀ b : ℚ, VFC.sameOver {0} (b • rankReferenceChain) z ↔ b • c₀ = c := fun b =>
    hsame _ z _ c (hs b).1 hz (hs b).2 hc
  exact ⟨a, (key a).2 ha.symm, fun b hb => hau b ((key b).1 hb).symm⟩

end ImplicitAtlas.Impl.Homology.SurfaceTop
