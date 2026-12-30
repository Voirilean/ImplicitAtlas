# Review for `XT3_HF_CAP_FLOW`

## Target & Specification Check
- Target: `ImplicitAtlas.Full.HF.CappedGeometrySplit.FlowStep` (Pardon arXiv:1309.2370v6 Def. 10.1.2, p. 101).
- Exported declaration: `ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic.proved`.
- Verified `src/Targets/XT3_HF_CAP_FLOW.lean` matches the exported declaration name and type exactly.
- Edge cases (`X = Empty`, `dim E = 0`, arbitrary `F : Flow H` unconstrained outside `[0, 1]`, disconnected `X`) are all handled without extra hypotheses or weakened conclusions.

## Proof Architecture
- `TimeCircle.lean`: Compact Hausdorff smooth 1-manifold `TimeCircle ≃ₜ AddCircle (1 : ℝ)` via two open interval charts `chartIoo (-1/2)` and `chartIoo 0`, constant-translation transition maps, `tangentCoordChange = id`, and uniqueness of unit-speed curves.
- `HamiltonianChart.lean`: Smooth pullback symplectic form `chartSympForm`, smooth local Hamiltonian vector field `chartHamField`, and chart ODE pushforward `hasDerivAt_chart_floerSolution`.
- `Suspension.lean`: Autonomous suspension vector field `(1, X_{H_θ})` on `TimeCircle × X`, invoking `GradientFlowExistence.exists_flow` to obtain a global two-sided smooth flow `Φ : ℝ → X → X` whose time-one fixed points are automatically 1-periodic on `ℝ` via the suspension group law, yielding `canonicalFlow`.
- `Uniqueness.lean`: Local spatial Lipschitz estimate on `chartHamField`, Grönwall inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`), and supremum connectivity for interval uniqueness `floerSolution_eq_on_Icc` and `flow_unique`.
- `Periodic.lean`: `periodic_eq_flowLoop` and `fixedSet_joined_iff_existsUnique_periodic`.
- `Basic.lean`: Exports `proved : FlowStep`.

## Verification & Hygiene
- Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, or `unsafe`.
- All smoothness orders use `∞` (not `⊤`).
- Only `ownedPaths` modified (`src/ImplicitAtlas/Impl/Full/XP/Completion/HamiltonianFloer/CappedGeometry/Flow/*` and `notes/XT3_HF_CAP_FLOW.tex`).
- Aligned LaTeX documentation written in `notes/XT3_HF_CAP_FLOW.tex`.
