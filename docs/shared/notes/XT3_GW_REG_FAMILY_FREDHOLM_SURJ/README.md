# XT3_GW_REG_FAMILY_FREDHOLM_SURJ (`CentralSurjective`)

This note summarizes the formalized proof of

```lean
ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.NearbyIndex →
ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.CentralSurjective
```

under `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/GeometricFamily/Fredholm/CentralSurjective/` (41 modular Lean files, 0 `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`, 0 compiler warnings) together with `notes/XT3_GW_REG_FAMILY_FREDHOLM_SURJ.tex`.

## Proof Architecture

1. **Functional-analytic reduction (`ClosedRange.lean`, `OuterCoeff.lean`)**:
   - From `NearbyIndex`, `(w.f 0).D` is Fredholm and hence has closed range.
   - The outer-coefficient map `coeffMap w : (w.f 0).X →ₗ[ℝ] I.Z` is surjective with closed finite-codimensional kernel.
   - By `surjective_pair_of_closed_dense_and_coeff_surj`, surjectivity of `ξ ↦ ((w.f 0).D ξ, g.q (w.coeff 0 ξ))` reduces to exhibiting a dense subset `smoothCompactSet w ⊆ (w.f 0).H` contained in `(w.f 0).D '' ker (coeffMap w)`.

2. **Density of smooth compactly supported forms (`DenseTarget*.lean`, `ChartPartition*.lean`, `ChartMollify*.lean`, `WeakDiffeo*.lean`, `NodeCutoff*.lean`, `PeriodicL2.lean`, `CoreDiskL2.lean`, `FormMatrixL2.lean`, `MollifyTransfer.lean`, `TargetMollifyBound.lean`)**:
   - Any target `η : (w.f 0).H` is truncated far down the cylindrical ends via smooth neck cutoffs (`NodeCutoff*`), leaving an arbitrarily small `H^{k-1, δ}` tail.
   - The truncated form is decomposed with a smooth partition of unity over core disks and cylindrical strips, mollified in local coordinates, and reassembled into `η_s ∈ smoothCompactSet w`.
   - Core disks, upper cylindrical strips (`1/8 ≤ y 1 ≤ R + 4`), and the low cylindrical collar (`0 < y 1 ≤ 1/8`, pulled back from core disks via `frame_change_smooth` and `pullback_mat_diffeo_L2_on_ball`) are bounded uniformly in `H^{k-1, δ}` to prove `dense_smoothCompactSet`.

3. **Elliptic regularity and weighted transfer (`CentralEquiv.lean`, `ModelTargetPullback.lean`, `ChartFieldC1.lean`, `EllipticBootstrap.lean`, `SmoothCoreSource.lean`, `SmoothCylSource.lean`, `ChartLinSetup.lean`, `ChartLinRaw.lean`, `ChartLinearization.lean`, `WeightedTransfer.lean`)**:
   - Given `η ∈ smoothCompactSet w`, its pullback `y_η : M.Y` is smooth on the normalization of the central curve (`ModelTargetPullback`).
   - Regularity of the stabilizing slice (`g.D.S.RegularWith`) produces a `C¹` linearized solution `(u₁, e₁)` with vanishing outer-coefficient projection (`(supported ...).mkQ (M.coeff e₁) = 0`).
   - Local elliptic bootstrapping (`EllipticBootstrap`, `ChartFieldC1`) upgrades `M.ξ u₁` from `C¹` to `C^∞` on the normalization, yielding finite `SourceSq` norm on both core disks (`SmoothCoreSource`) and cylindrical ends (`SmoothCylSource`), and hence a source element `ξ₁ : (w.f 0).X`.
   - Differentiating the local chart representation (`ChartLinRaw`, `ChartLinearization`) and comparing with the `g.tube` family linearization (`WeightedTransfer`) shows `(w.f 0).D ξ₁ = η` and `g.q (w.coeff 0 ξ₁) = 0`.
   - `Basic.lean` assembles the four pillars into `Basic.proved`.
