# PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN — handoff after complete proof / blocked acceptance

Date: 2026-12-25 (session `aaacb313-ba90-43bb-af2c-691f3a2a8137`, user Voirilyn).

## Status

The mathematical work is **complete and verified**:

* `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Node/KSFamily/Openness/Basic.lean`
  (89 lines) proves
  `ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.ksInjectiveOpen_nodal`
  and compiles (`check --kind LEAN`, job `bbd34971-82c5-4e23-ada4-b7374df991bf` PASSED).
* The locked target
  `src/Targets/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN.lean` compiles against it
  (`check --kind LEAN`, job `128a8cc5-9e52-45ab-bc7b-280d460b5937` PASSED).
* `#print axioms ksInjectiveOpen_nodal` reports only `propext`, `Classical.choice`,
  `Quot.sound` (job `1fd9a9f3-63ec-443f-8661-66250281e9bb` PASSED).
* `notes/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN.tex` (155 lines) is written.
* `check --kind SOURCE` PASSED (2389 Lean files).

## Remaining blocker (non-mathematical)

`finish` fails only in the central axiom audit (job `66e33014-32c7-4be9-ae7e-11ff05057470`):

```
VoirileanAxiomAudit.lean:1070:0: error: import Targets.«PR_ANALYSIS_DM2-CHARTS-SMOOTH-KSFAM-OPEN»
failed, environment already contains 'verify_ksfam_open'
from Targets.«PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN»
```

The target files are locked read-only and both declare a root-namespace theorem
`verify_ksfam_open`.  The authorized maintenance card `FIX_TARGET_ROOT_NAME_COLLISIONS`
(`priority 2000`, READY) is the only intended fix: it renames this card's target theorem to
`verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_OPEN` (statement/imports/proof term unchanged).
That maintenance card was blocked from being claimed while this card held an active session;
the session has been released with a give-up so the maintenance card can be claimed.

## Recovery after `FIX_TARGET_ROOT_NAME_COLLISIONS` is COMPLETED

1. Copy `docs/shared/notes/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN-drafts/Basic.lean` to
   `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Node/KSFamily/Openness/Basic.lean`.
2. Copy `docs/shared/notes/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN-drafts/notes.tex` to
   `notes/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN.tex`.
3. `vl.sh check --kind LEAN --path src/Targets/PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-OPEN.lean --wait`
   should pass (the target's proof term `...KSFamily.ksInjectiveOpen_nodal` is unchanged by the
   rename).
4. `vl.sh finish --wait` should now pass the axiom audit for the rename fix.

The proof depends on completed sibling modules:
`Openness.Limit.Basic.exists_nonzero_lift_of_tendsto`,
`Openness.Rigid.Basic.zero_vertical_lift_nodal`, and the internal
`exists_node_cover` / `normalize_lifts` of the `LIMIT` module.  No edits to `Targets/` or
`Specs/` and no imports of `Targets.*` are used.
