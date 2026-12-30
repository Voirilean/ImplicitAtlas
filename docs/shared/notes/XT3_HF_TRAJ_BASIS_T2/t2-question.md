# `XT3_HF_TRAJ_BASIS_T2`: `GlueRel` Asymmetry Note & Pause State

- **Card**: `implicit-atlas:XT3_HF_TRAJ_BASIS_T2` (`GromovBasisAndT2Step`)
- **Session**: `4fbadce4-fdd5-471c-8c09-23d231f0d07f` (kept `ACTIVE`, awaiting `FIX_HF_TRAJ_NODE_SIDES`)
- **Owned paths**: `src/ImplicitAtlas/Impl/Full/XP/Completion/HamiltonianFloer/TrajBasisT2` and `notes/XT3_HF_TRAJ_BASIS_T2.tex` (both clean/untouched in remote workspace).

## Confirmed Root Cause (Pre-`FIX_HF_TRAJ_NODE_SIDES`)

- `src/ImplicitAtlas/Specs/Full/AN/Floer/CylinderTree.lean:391-393` defines `FloerCylinderTree.GlueRel` asymmetrically on bubble nodes: `(bubbleNode n 0, bubbleNode n 1)`, while `T.glueSetoid`, `T.Curve`, `T.nodeAdjacency`, `T.cylinder_node`, and `building.map_node` are symmetric.
- `src/ImplicitAtlas/Specs/Full/HF/StableTrajectories.lean:241-244, 273-276` requires `FloerTrajectoryData.Match` / `FloerTrajectory.Match` (`glue`, `glue_symm`) to preserve the directed `GlueRel`.
- Minimal geometric instance: `S² = AN.RiemannSphere` with Fubini–Study `ω`, `J = i`, height Hamiltonian `H(z) = 1/(2(1+|z|²))`, `k = 1`, `nBranch = 2`, `nBubble = 1`, main cylinder constant `∞`, bubble branch `id : S² → S²`. Swapping `bubbleNode 0 0 ↔ bubbleNode 0 1` yields two stable trajectories `trajA`, `trajB` that are non-isomorphic under directed `Match.glue`, yet have identical `glueSetoid`, `Curve`, and `wholeGraph` for transported auxiliary markings, hence are topologically inseparable in `gromovTopology D`.
- Counterexample build paused per coordinator directive `#253` (independent confirmation by `maintain` + maintenance card `FIX_HF_TRAJ_NODE_SIDES` underway; local draft retained in `sessions/4fbadce4-fdd5-471c-8c09-23d231f0d07f/Counterexample.lean`, not claimed fully compiled).

## Next Step After `FIX_HF_TRAJ_NODE_SIDES` Lands

Once `FIX_HF_TRAJ_NODE_SIDES` is integrated and `@coordinator` wakes `traj-bt2`, implement `BallsPresentGromov D` and `@T2Space _ (gromovTopology D)` modularly under `TrajBasisT2/` plus `notes/XT3_HF_TRAJ_BASIS_T2.tex`, verify via `vl.sh check --kind LEAN`, and submit asynchronously per `#245`.
