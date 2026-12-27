import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.PL.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.PL
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

theorem verify_XT3_TRF_FIT_EUCLID :
    ∀ (N m : ℕ)
      (X : Fin m → Type) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      (T : ∀ i, Tri (X i))
      (c : ∀ i, (T i).V → VFC.Rn N),
      (∀ i, Function.Injective (fun x : X i => ∑ v, lam (T i) x v • c i v)) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (T' : ∀ i, Tri (X i)) (c' : ∀ i, (T' i).V → VFC.Rn N),
        (∀ i, ∀ x : X i, dist (∑ v, lam (T' i) x v • c' i v)
                                (∑ v, lam (T i) x v • c i v) ≤ ε) ∧
        (∀ i, Function.Injective (fun x : X i => ∑ v, lam (T' i) x v • c' i v)) ∧
        (∀ i j (A : Finset (T' i).V) (B : Finset (T' j).V),
          A ∈ (T' i).F → B ∈ (T' j).F →
          geoFace (c' i) A ∩ geoFace (c' j) B = ∅ ∨
          ∃ (A' : Finset (T' i).V) (B' : Finset (T' j).V),
            A' ∈ (T' i).F ∧ B' ∈ (T' j).F ∧ A' ⊆ A ∧ B' ⊆ B ∧
            geoFace (c' i) A' = geoFace (c' i) A ∩ geoFace (c' j) B ∧
            geoFace (c' j) B' = geoFace (c' i) A ∩ geoFace (c' j) B) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.PL.proved
