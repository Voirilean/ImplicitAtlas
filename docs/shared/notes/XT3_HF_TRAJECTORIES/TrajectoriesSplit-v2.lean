import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit

/-!
# Split contract for `XT3_HF_TRAJECTORIES` (v2)

Pardon, arXiv:1309.2370v6, Definition 10.2.3(iv)–(v) and Appendices B.9, C.9.

Parent reduction provides a zero-`sorry` conditional reduction to `TrajectoriesStep` using four
parent modules (distinguishing unconditional results from conditional reductions):
- `TreePresentation.lean`: unconditional proof of `TreePresentationAll` and `∀ k T, TreeIsMarkedCurve T`.
- `HigherGenusExtension.lean`: conditional extension of stable genus-0 metrics/charts to full
  `DM.CurveMetrics`/`DM.CurveCharts` — derives `GW.ContinuousFibres C` conditionally on the stable
  genus-0 fibre continuity hypothesis `hData.continuousFibres0`, placing `emptyCurvePatch` solely
  as a formal empty-patch extension inhabiting `DM.CurveCharts` on unconstrained higher-genus
  (`g > 0`) / unstable (`n < 3`) slots (NOT a covering atlas of higher-genus curves).
- `FaceMap.lean`: conditional proof `faceMapStatement_proved` of `FaceMapStatement`, taking
  `hCT : HF08CompactTrajectoryGeometry M` and genus-0 pointed-curve topology uniqueness `hUniq`
  as explicit hypotheses.
- `MetricIndependence.lean`: `compactSpace_graphSpace`, `exists_compatible_metric_graphSpace`, and
  conditional Heine–Cantor metric independence `gromovTopology_eq_of_points_top_eq` given
  compactness and topology agreement on `PointedClasses 0 (2 + r)`.

The six parallel `PROOF` sub-obligations below carry zero mutual dependencies, zero higher-genus
Deligne–Mumford geometry, and zero over-strengthening over weak `GraphMetric.HasUniversalTopology`:
1. `Genus0UniversalStep` (`XT3_HF_TRAJ_DM_GENUS0`): pure stable genus-0 (`g = 0, 2 + r ≥ 3`)
   universal curve metrics and holomorphic charts satisfying `Genus0DMData`.
2. `Genus0TopologyUniqueStep` (`XT3_HF_TRAJ_DM_UNIQUE`): substantive analytic comparison proving
   topological uniqueness of `PointedClasses 0 (2 + r)` (`r ≥ 1`) for any `(C', A')` admitting
   genus-0 `atlasComparison` and `GW.ContinuousFibres C'`. Because `A'` lacks
   `GW.CurvePatchHolomorphic` and `AN.NodalGeometry` (`NodalFamily.lean:108–114, 129–136`) only
   guarantees `smooth_j` on the smooth locus `F.smoothLocus` (away from nodes), neither a uniform
   quasiconformal dilatation bound across nodes nor automatic cross-atlas `CurvePatch.compatible`
   can be assumed; deriving topology coincidence from `AN.NodalGeometry` + `patchTopology` +
   `GW.ContinuousFibres C'` is a genuine open analytic obligation assigned to this child.
3. `GromovBasisAndT2Step` (`XT3_HF_TRAJ_BASIS_T2`): `BallsPresentGromov D` and `T2Space`
   specifically for `D.curves = C` over a canonical `Genus0DMData C A`.
4. `GromovCompactnessStep` (`XT3_HF_TRAJ_COMPACT`): `CompactSpace (gromovTopology D)` specifically
   for `D.curves = C` over a canonical `Genus0DMData C A` with `BallsPresentGromov D`.
5. `ActionMapStep` (`XT3_HF_TRAJ_ACTION`): `ActionStatement` (recapping action of `capChangeGroup X`
   on intermediate capped orbits and Gromov continuity).
6. `ProductMapStep` (`XT3_HF_TRAJ_PRODUCT`): `ProductMapStatement` (concatenation of stable Floer
   trajectories with `ProductMatch` and Gromov continuity).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.TrajectoriesSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit

/-- Marked-curve presentation and rigid auxiliary markings for every Floer cylinder tree
(Pardon Def. 10.2.2(i), Def. 9.1.1, Appendix B.1). Proved directly in the parent reduction. -/
noncomputable def TreePresentationAll : Prop :=
  ∀ (k : ℕ) (T : AN.FloerCylinderTree k),
    Nonempty (FloerCurvePresentation T) ∧
    ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid

/-- Canonical genus-0 (`g = 0`, `2 + r ≥ 3`) universal curve package on `(C, A)`:
holomorphic `CurvePatch` charts, `atlasComparison`, `lastSectionComparison`,
`rigidCurveComparison`, `localRemarking`, permutation symmetry `reorderClass`, and fibre continuity
at every stable genus-0 slot `(0, 2 + r)`. No higher-genus (`g > 0`) or unstable (`n < 3`) slot of
`C` or `A` is constrained. -/
structure Genus0DMData (C : DM.CurveMetrics) (A : DM.CurveCharts) : Prop where
  atlas : ∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)),
    DM.atlasComparison C (A 0 (2 + r) h)
  holomorphic : ∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)) (x : DM.StableClasses 0 (2 + r)),
    GW.CurvePatchHolomorphic (A 0 (2 + r) h x)
  lastSection : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    DM.lastSectionComparison C 0 (2 + r)
  rigidCurve : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    DM.rigidCurveComparison C 0 (2 + r)
  localRemarking : ∀ (ℓ r : ℕ) (hℓ : DM.stableRange 0 (2 + ℓ)) (hr : DM.stableRange 0 (2 + r))
    (x : DM.StableClasses 0 (2 + ℓ)) (y : DM.StableClasses 0 (2 + r)),
    DM.localRemarking (n := 2) (ℓ := ℓ) (r := r) (A 0 (2 + ℓ) hℓ x) (A 0 (2 + r) hr y)
  reorder : ∀ (r s : ℕ) (σ : Equiv.Perm (Fin s)),
    DM.stableRange 0 (2 + r + s) →
    letI := C.curves 0 (2 + r + s)
    Continuous (DM.reorderClass (g := 0) (n := 2 + r) σ)
  continuousFibres0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    ∀ (M : DM.StableMarked 0 (2 + r)),
      letI := C.points 0 (2 + r)
      Continuous (GW.intoUniversal M)

/-- Child 1 (`XT3_HF_TRAJ_DM_GENUS0`): existence of pure genus-0 (`g = 0, 2 + r ≥ 3`) metrics and
holomorphic charts whose every extension to `(DM.CurveMetrics, DM.CurveCharts)` satisfies
`Genus0DMData`. Requires zero higher-genus Deligne–Mumford geometry. -/
noncomputable def Genus0UniversalStep : Prop :=
  ∃ (curves0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (charts0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
      DM.StableClasses 0 (2 + r) → DM.CurvePatch 0 (2 + r)),
    ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
      (∀ r h, C.curves 0 (2 + r) = curves0 r h) →
      (∀ r h, C.points 0 (2 + r) = points0 r h) →
      (∀ r h, A 0 (2 + r) h = charts0 r h) →
      Genus0DMData C A

/-- Child 2 (`XT3_HF_TRAJ_DM_UNIQUE`): substantive analytic comparison proving topological
uniqueness of `PointedClasses 0 (2 + r)` (`r ≥ 1`) for any `(C', A')` admitting genus-0
`atlasComparison` and `GW.ContinuousFibres C'`. Note that `A'` does NOT carry
`GW.CurvePatchHolomorphic` and `AN.NodalGeometry` (`NodalFamily.lean:108–114, 129–136`) only
guarantees `smooth_j` on `F.smoothLocus` (away from nodes), so neither a uniform quasiconformal
dilatation bound across nodes nor cross-atlas `CurvePatch.compatible` may be assumed without proof. -/
noncomputable def Genus0TopologyUniqueStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    ∀ (C' : DM.CurveMetrics) (A' : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C' (A' 0 (2 + r) h)) →
      GW.ContinuousFibres C' →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C'.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Child 3 (`XT3_HF_TRAJ_BASIS_T2`): Gromov neighborhood-basis presentation (`BallsPresentGromov`)
and Hausdorff separation (`T2Space`) for `D` over a canonical holomorphic `Genus0DMData C A`
(Pardon Def. 10.2.3(iv), §§9.1, B.9, C.9). -/
noncomputable def GromovBasisAndT2Step : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D ∧
      @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Child 4 (`XT3_HF_TRAJ_COMPACT`): Gromov compactness (`CompactSpace`) for `D` over a canonical
holomorphic `Genus0DMData C A` with `BallsPresentGromov D` (Pardon Def. 10.2.3(iv), §§B.9, C.9,
B.11, C.11). -/
noncomputable def GromovCompactnessStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Child 5 (`XT3_HF_TRAJ_ACTION`): recapping action of `capChangeGroup X` on Floer trajectories
and its Gromov continuity (Pardon Def. 10.2.3(v)). -/
noncomputable def ActionMapStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    Genus0TopologyUniqueStep →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      HF08CompactTrajectoryGeometry M →
      (∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
        (D : GraphMetric (GraphSpace X n)),
        D.curves = C → BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) →
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (a : capChangeGroup X) (γm γm' : σ.Orbit 0)
        (γp γp' : σ.Orbit (Fin.last n))
        (hm : Recapped a γm γm') (hp : Recapped a γp γp'),
        ActionStatement σ a γm γm' γp γp' hm hp

/-- Child 6 (`XT3_HF_TRAJ_PRODUCT`): concatenation product maps on Floer trajectory moduli spaces
and their Gromov continuity (Pardon Def. 10.2.3(iv)). -/
noncomputable def ProductMapStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    Genus0TopologyUniqueStep →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      HF08CompactTrajectoryGeometry M →
      (∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
        (D : GraphMetric (GraphSpace X n)),
        D.curves = C → BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) →
      ∀ n m l (e : AN.FloerSimplex.Face m n) (f : AN.FloerSimplex.Face l n)
        τ υ (σ : AN.FloerHamiltonianSimplex M.symp n) h g i j k a b c d p q u v w,
        ProductMapStatement e f τ υ σ h g i j k a b c d p q u v w

end ImplicitAtlas.Full.HF.TrajectoriesSplit
end
