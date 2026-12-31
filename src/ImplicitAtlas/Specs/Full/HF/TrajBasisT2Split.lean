import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit

/-!
# Flat 2-child split contract for `XT3_HF_TRAJ_BASIS_T2` (`GromovBasisAndT2Step`)

Pardon, arXiv:1309.2370v6, Definition 10.2.3(iv), §9.1, and Appendices B.9, C.9.

Separates `GromovBasisAndT2Step` into two mutually independent (`dependsOn = []`) flat `PROOF`
obligations:
1. `GromovBasisPresentStep` (`XT3_HF_TRAJ_BASIS_PRESENT`):
   Establishes `BallsPresentGromov D` (universal topology, rigid auxiliary markings, and
   equivalence of local `floerBall` neighborhood filters across rigidifications) over a canonical
   holomorphic `Genus0DMData C A`. Independent of the `Match.glue` bubble-node orientation fix
   (`FIX_HF_TRAJ_NODE_SIDES`).
2. `GromovHausdorffStep` (`XT3_HF_TRAJ_BASIS_HAUSDORFF`):
   Given `BallsPresentGromov D`, establishes `@T2Space _ (gromovTopology D)` by reconstructing an
   isomorphism `FloerTrajectory.Iso` from arbitrarily close `wholeGraph`s (cleanly isolated to
   await `FIX_HF_TRAJ_NODE_SIDES`).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.TrajBasisT2Split

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

/-- Child 1 (`XT3_HF_TRAJ_BASIS_PRESENT`): Gromov neighborhood-basis presentation
(`BallsPresentGromov D`) over a canonical holomorphic `Genus0DMData C A`
(Pardon Def. 10.2.3(iv), §§9.1, B.9, C.9). -/
noncomputable def GromovBasisPresentStep : Prop :=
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
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D

/-- Child 2 (`XT3_HF_TRAJ_BASIS_HAUSDORFF`): Hausdorff separation (`T2Space`) of
`gromovTopology D` assuming `BallsPresentGromov D` over a canonical holomorphic
`Genus0DMData C A` (Pardon Def. 10.2.3(iv), §§9.1, B.9, C.9). -/
noncomputable def GromovHausdorffStep : Prop :=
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
      @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

end ImplicitAtlas.Full.HF.TrajBasisT2Split
end
