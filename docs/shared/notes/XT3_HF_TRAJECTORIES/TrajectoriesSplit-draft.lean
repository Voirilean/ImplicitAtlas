import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit

/-!
# Flat split specification for `XT3_HF_TRAJECTORIES`

Decomposes `ImplicitAtlas.Full.HF.HamiltonianFloerSplit.TrajectoriesStep` (Pardon,
arXiv:1309.2370v6, Def. 10.2.2–10.2.3 (pp. 102–104), §§9.1–9.2, B.1, B.9, B.11, C.1, C.9, C.11)
into six mutually independent flat `PROOF` obligations with explicit hypothesis currying and
zero shared-witness quantifier inversion:

1. `TreePresentationStep` (`XT3_HF_TRAJ_TREE`): `FloerCurvePresentation T` and rigid auxiliary
   markings `FloerAuxMarks T r` (`r > 0`) for every `T : AN.FloerCylinderTree k`.
2. `Genus0UniversalStep` (`XT3_HF_TRAJ_DM_GENUS0`): genus-0 Deligne–Mumford universal curve
   metrics `C : DM.CurveMetrics` and holomorphic charts `A : DM.CurveCharts` satisfying
   `CurvePatchHolomorphic`, `atlasComparison`, `lastSectionComparison`, `rigidCurveComparison`,
   `GW.ContinuousFibres`, `DM.reorderClass` continuity, and topological uniqueness of
   `DM.PointedClasses 0 (2 + r)` among all `CurveMetrics` admitting `atlasComparison` and
   `GW.ContinuousFibres`.
3. `GromovBasisAndT2Step` (`XT3_HF_TRAJ_BASIS_T2`): `BallsPresentGromov D` and
   `T2Space (gromovTopology D)` for every `GraphMetric` `D` with `D.HasUniversalTopology`.
4. `GromovCompactnessStep` (`XT3_HF_TRAJ_COMPACT`): `CompactSpace (gromovTopology D)` for every
   `GraphMetric` `D` with `D.HasUniversalTopology` (energy bounds, quantization, bubbling, and
   subsequential Gromov convergence).
5. `FaceAndActionStep` (`XT3_HF_TRAJ_FACE_ACTION`): `FaceMapStatement` (injective, continuous,
   closed simplex face maps) and `ActionStatement` (continuous `π`-recapping action).
6. `ProductMapStep` (`XT3_HF_TRAJ_PRODUCT`): `ProductMapStatement` (broken-trajectory
   concatenation with `ProductMatch` and Gromov continuity via genus-0 curve clutching).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.TrajectoriesSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit

/-- Uncurried marked-curve presentation and rigid auxiliary markings for every Floer cylinder tree
(Pardon Def. 10.2.2(i), Def. 9.1.1, Appendix B.1). -/
noncomputable def TreePresentationAll : Prop :=
  ∀ (k : ℕ) (T : AN.FloerCylinderTree k),
    Nonempty (FloerCurvePresentation T) ∧
    ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid

/-- Uncurried genus-0 Deligne–Mumford universal curve metrics, holomorphic charts, last-section and
rigid-curve comparisons, fibre continuity, permutation symmetry, and topological uniqueness of
`PointedClasses 0 (2 + r)` among all `CurveMetrics` admitting `atlasComparison` and
`ContinuousFibres` (Pardon §§9.1–9.2, B.1, C.1). -/
noncomputable def Genus0UniversalAll : Prop :=
  ∃ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)),
      (∀ x, GW.CurvePatchHolomorphic (A 0 (2 + r) h x)) ∧
      DM.atlasComparison C (A 0 (2 + r) h) ∧
      DM.lastSectionComparison C 0 (2 + r) ∧
      DM.rigidCurveComparison C 0 (2 + r)) ∧
    GW.ContinuousFibres C ∧
    (∀ (r s : ℕ) (σ : Equiv.Perm (Fin s)),
      letI := C.curves 0 (2 + r + s)
      Continuous (DM.reorderClass (g := 0) (n := 2 + r) σ)) ∧
    (∀ (C' : DM.CurveMetrics) (A' : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C' (A' 0 (2 + r) h)) →
      GW.ContinuousFibres C' →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C'.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)

/-- Uncurried Gromov neighborhood-basis presentation (`BallsPresentGromov`) and Hausdorff separation
(`T2Space`) for every `GraphMetric` with universal topology (Pardon Def. 10.2.3(iv), §§9.1, B.9, C.9). -/
noncomputable def GromovBasisAndT2All : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (D : GraphMetric (GraphSpace X n)),
    D.HasUniversalTopology →
    BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D ∧
    @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Uncurried Gromov compactness (`CompactSpace`) for every `GraphMetric` with universal topology
(Pardon Def. 10.2.3(iv), §§B.9, C.9, B.11, C.11). -/
noncomputable def GromovCompactnessAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (D : GraphMetric (GraphSpace X n)),
    D.HasUniversalTopology →
    @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Uncurried `HF08CompactTrajectoryGeometry` across all closed symplectic manifolds. -/
noncomputable def CompactTrajectoryAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    HF08CompactTrajectoryGeometry M

/-- Uncurried face maps and `π`-recapping action maps (Pardon Def. 10.2.3(iv)–(v)). -/
noncomputable def FaceAndActionAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    (∀ n m (e : AN.FloerSimplex.Face m n) τ (σ : AN.FloerHamiltonianSimplex M.symp n)
      h i j a b p q u v, FaceMapStatement e τ σ h i j a b p q u v) ∧
    (∀ n (σ : AN.FloerHamiltonianSimplex M.symp n) g a b p q u v,
      ActionStatement σ g a b p q u v)

/-- Uncurried concatenation product maps (Pardon Def. 10.2.3(iv)). -/
noncomputable def ProductMapAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    ∀ n m l (e : AN.FloerSimplex.Face m n) (f : AN.FloerSimplex.Face l n)
      τ υ (σ : AN.FloerHamiltonianSimplex M.symp n) h g i j k a b c d p q u v w,
      ProductMapStatement e f τ υ σ h g i j k a b c d p q u v w

/-! ### The six flat child obligations -/

/-- Child 1 (`XT3_HF_TRAJ_TREE`): marked-curve presentation and rigid auxiliary markings. -/
noncomputable def TreePresentationStep : Prop := TreePresentationAll

/-- Child 2 (`XT3_HF_TRAJ_DM_GENUS0`): genus-0 Deligne–Mumford universal curve topology. -/
noncomputable def Genus0UniversalStep : Prop := Genus0UniversalAll

/-- Child 3 (`XT3_HF_TRAJ_BASIS_T2`): Gromov neighborhood-basis presentation and T2 separation. -/
noncomputable def GromovBasisAndT2Step : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
    TreePresentationAll → Genus0UniversalAll → GromovBasisAndT2All

/-- Child 4 (`XT3_HF_TRAJ_COMPACT`): Floer energy bounds, bubbling, and Gromov compactness. -/
noncomputable def GromovCompactnessStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
    TreePresentationAll → Genus0UniversalAll → GromovBasisAndT2All → GromovCompactnessAll

/-- Child 5 (`XT3_HF_TRAJ_FACE_ACTION`): simplex face maps and `π`-recapping action. -/
noncomputable def FaceAndActionStep : Prop :=
  ContinuationAll → CappedGeometryAll → TreePresentationAll →
    Genus0UniversalAll → CompactTrajectoryAll → FaceAndActionAll

/-- Child 6 (`XT3_HF_TRAJ_PRODUCT`): broken-trajectory concatenation product maps. -/
noncomputable def ProductMapStep : Prop :=
  ContinuationAll → CappedGeometryAll → TreePresentationAll →
    Genus0UniversalAll → CompactTrajectoryAll → ProductMapAll

end ImplicitAtlas.Full.HF.TrajectoriesSplit
end
