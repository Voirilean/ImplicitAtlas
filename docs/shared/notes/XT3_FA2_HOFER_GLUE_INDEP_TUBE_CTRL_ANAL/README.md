# Shared Backup & Build Analysis: `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL`

- **Card**: `implicit-atlas:XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL` (`kind: PROOF`, `splitDepth: 6`)
- **Active Session**: `89389754-b494-49c9-b21b-7438cbca557f`
- **Target**: `ImplicitAtlas.Full.EL.FloerTubeAnalyticControl` exported as `proved` in `.../ChoiceIndep/Tube/Ctrl/Anal/Basic.lean`
- **Snapshot**: 32 Lean modules + `note.tex` + `review.md` (post-`023c7de5` 2-line fix in `RightInvMain.lean`)

## 1. Key Changes Since `c13b14f5` / `cabe47d3`
1. **Slow linters disabled in all 32 modules**: added `set_option linter.unusedVariables false`, `set_option linter.unusedTactic false`, `set_option linter.unusedSectionVars false` across all 32 files (eliminated ~62% CPU overhead).
2. **`RightInv.lean` decoupled from `GluedSplit`**: `RightInv.lean` now imports `DeformFamily`, `GluedSplitTransfer`, `ShiftOps` (instead of `GluedSplit`), allowing `RightInv` + `RightInvPatchHelpers` to compile in parallel with `GluedSplitCollar -> GluedSplitW/Y -> GluedSplit`.
3. **6-way parallel patch modules**: extracted `RightInvPatch1Neck.lean` (728L) and `RightInvPatch2Neck.lean` (714L) from `RightInvPatch1.lean` and `RightInvPatch2.lean`, so all six heavy patch sub-modules (`RightInvPatch{1,2}{Op,Tail,Neck}`) depend only on `GluedSplit` + `RightInvPatchHelpers` and compile simultaneously.
4. **`RightInvPatch1.lean` & `RightInvPatch2.lean` slimmed & de-slowed**: removed ~60 lines of dead helper `have`s each, saved `hQ1_rep_raw`/`hQ2_rep_raw` to avoid `isDefEq` unfolding `neckDeformStage`/`tail1Stage`/`tail2Stage` at helper call sites, shadowed `hglueY1_rep`/`hglueY2_rep` cleanly, replaced `nlinarith` and all 44 bare `linarith` calls per file with `linarith only [...]` (both now finish even faster than `EndpointL2`).
5. **Bulk safe `linarith only [...]` upgrades across 17 files**: upgraded 250+ verified `linarith [...]` calls (`hL_tail`/`G.hM_all_ge`, `G.hC_eq_pos`, `G.hC_a₀_pos`, `B.hM_*`).
6. **`023c7de5` vs `cabe47d3` (`RightInvMain.lean` `whnf` fix)**:
   - In `cabe47d3` (`7162/7164`, `RESOURCE_FAILED` at 1200s), `RightInvMain.lean` passed `renormTubeDeformFamily qf.F₀ D.eW D.eY` directly into a theorem whose signature projected `.d₁` and `.transport.*` 30+ times, causing an 8–12 min kernel `whnf` hang.
   - In `023c7de5`, we factored `RightInvMain.lean` into `build_right_inv_at_L` (opaque `F`) + `build_right_inv_renorm` (reduces `renormTubeDeformFamily` once over opaque variables `F₀, W', Y', eW, eY`) so `exists_uniform_right_inv` never mentions `renormTubeDeformFamily`.
   - Result in `023c7de5` (clean full build from `pool=verified`, `matched=4724/4724` on `starry-sky-155-ubuntu`): **total runtime dropped to `12m54s` (`774s`, >2 min under the 900s `ACCEPTANCE` cap!)** with **ZERO timeouts anywhere**! `RightInvMain.lean` only had 2 trivial 1-line errors:
     - L199: `rw [← hglue_id]` rewrote `y₀` on RHS too → fixed via `conv_lhs => rw [← hglue_id]`;
     - L438: `linarith only [heq, hCerr_le, hexp_le]` → fixed via `rw [heq]; linarith only [hCerr_le, hexp_le]`.
   - Both fixes are already applied in this backup and uploaded to the session.

## 2. 32-Module Import DAG & Verification Boundary
- **Layer 0**: `LinearAlgebra` (PASSED `023c7de5`), `TailHelpers` (PASSED `023c7de5`)
- **Layer 1**: `ConstOrbitStage`, `NeckBoxHelpers`, `OperatorLocality`, `SectionTransfer` (all 4 PASSED `023c7de5`)
- **Layer 2**: `ShiftOps` (`NeckBoxHelpers`, `SectionTransfer`), `NeckStageCore` (`NeckBoxHelpers`, `ConstOrbitStage`), `TailCutStages` (`ConstOrbitStage`) (all 3 PASSED `023c7de5`)
- **Layer 3**: `FixedConstants` (`ConstOrbitStage`, `OperatorLocality`, `ShiftOps`), `NeckCutStages` (`NeckStageCore`) (both PASSED `023c7de5`)
- **Layer 4**: `GluedSplitTransfer` (`FixedConstants`, `LinearAlgebra`), `DeformFamily` (`LinearAlgebra`, `NeckCutStages`, `OperatorLocality`, `SectionTransfer`), `EndpointL2Stage` (`NeckCutStages`, `ConstOrbitStage`) (all 3 PASSED `023c7de5`)
- **Layer 5**: `GluedSplitCollar` (`GluedSplitTransfer`, `DeformFamily`, `TailCutStages`), `RightInv` (`DeformFamily`, `GluedSplitTransfer`, `ShiftOps`) (both PASSED `023c7de5`)
- **Layer 6**: `GluedSplitW` (`GluedSplitCollar`), `GluedSplitY` (`GluedSplitCollar`), `RightInvPatchHelpers` (`RightInv`) (all 3 PASSED `023c7de5`)
- **Layer 7**: `GluedSplit` (`GluedSplitW`, `GluedSplitY`) (PASSED `023c7de5`)
- **Layer 8 (7-way parallel)**: `EndpointL2Metric` (`GluedSplit`, `EndpointL2Stage`), `RightInvPatch1Op`, `RightInvPatch1Tail`, `RightInvPatch1Neck`, `RightInvPatch2Op`, `RightInvPatch2Tail`, `RightInvPatch2Neck` (each imports `GluedSplit`, `RightInvPatchHelpers`) (all 7 PASSED `023c7de5`)
- **Layer 9 (3-way parallel)**: `EndpointL2` (`EndpointL2Metric`, `RightInv`), `RightInvPatch1` (`Patch1Op/Tail/Neck`), `RightInvPatch2` (`Patch2Op/Tail/Neck`) (all 3 PASSED `023c7de5`)
- **Layer 10**: `RightInvMain` (`RightInvPatch1`, `RightInvPatch2`) — 2-line fix applied post-`023c7de5`, awaiting `LEAN` check on `starry-sky-155-ubuntu`/`mac` (`4b4aac42` & `8c6e1f4e` landed on outdated 13 GiB `arch` worker and were cancelled)
- **Layer 11**: `Basic` (`RightInvMain`, `EndpointL2`) — awaiting `RightInvMain` completion in same `LEAN` check

## 3. Mathematical Split Feasibility Pre-Analysis (Read-Only; No Split Executed)
- **Current status**: Because `023c7de5` ALREADY built 30/32 modules + reached end of `RightInvMain` from `pool=verified (4724/4724)` in **`12m54s` (`774s`)**, splitting is **NOT currently needed** — once `Basic.lean` passes `LEAN` check, `ACCEPTANCE` is projected to pass in `~13.5m` (< 15m limit), and if extra margin is ever wanted, upgrading remaining bare `linarith` in `GluedSplitW/Y/GluedSplit` and `DeformFamily` easily recovers another 1–2 min without splitting.
- **If a split were ever needed (`splitDepth = 6`)**:
  - **Cleanest 2-layer mathematical boundary** (zero shared bloated private structures, cleanly expressible using existing public `Specs/Full/EL/` types):
    1. **Card A — Gluing-adapted Banach renorming & `e^{±δ L}`-cancelled deformation family** (`GluedSplit` interface): exports a lightweight public `SPEC` record `FloerTubeAdaptedFamily` bundling `F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`, `splitW/glueW`, `splitY/glueY`, `norm_eW/norm_eY`, `restrictW_le`, and `op_diff_le` (covering Layers 0–7, ~550s).
    2. **Card B1 — Uniform contractive right inverse `R₀`** (depends on Card A): exports `exists_uniform_right_inv` using only Card A's public `FloerTubeAdaptedFamily` (Layers 8–10, ~200s).
    3. **Card B2 — Uniform endpoint `L²` upper bounds & preglued kernel defect** (depends on Card A, parallel with B1): exports `exists_uniform_l2_bounds`, `exists_preglue_norm_bound`, `exists_preglue_defect_small`, `assemble_analytic_bound` (Layers 8–9, ~120s).
    4. **Final reduction (parent card)**: imports Card A + B1 + B2 + `L3.proved` + `L2Lower.proved` and closes `FloerTubeAnalyticControl` in ~200 lines (~20s).
  - **Practical obstacles to splitting**: (i) Card B1 (`RightInvPatch1/2`) currently needs `ConstOrbitSetup` + `FixedGluingConstants` + `GluedCollarProps` (`m1_to_xt1_s`, `T₁_src/tgt` collar identities) in addition to `GluedSplitData`, so exporting a clean `SPEC` boundary between A and B1 would require exposing ~120 lines of `SPEC` definitions for `ConstOrbitSetup`/`GluedSplitData`; (ii) `splitDepth` is already `6`, so another split pushes depth to `7` and adds multi-card `SPEC` + `ACCEPTANCE` overhead that is unnecessary now that single-card clean build time is already `~13 min`.
