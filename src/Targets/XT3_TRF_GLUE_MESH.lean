import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Mesh.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

theorem verify_XT3_TRF_GLUE_MESH :
    ∀ (X : Type) [TopologicalSpace X] [Nonempty X]
      (T : Tri X) (m : ℕ) (U : Fin m → Set X),
      (∀ i, IsOpen (U i)) → (∀ x : X, ∃ i, x ∈ U i) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (T' : Tri X) (N : ℕ),
        Fine T T' ε N ∧
          ∀ A ∈ T'.F, ∃ i, {x : X | supp (lam T' x) ⊆ A} ⊆ U i :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Mesh.proved
