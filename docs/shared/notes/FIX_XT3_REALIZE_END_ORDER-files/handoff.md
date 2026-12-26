# FIX_XT3_REALIZE_END_ORDER handoff (blocked by voided target card)

## Status (2026-12-26 08:30 UTC)

Session `b76ba56b-1f23-4567-b53c-2ae53cf5a2e7`, card `FIX_XT3_REALIZE_END_ORDER`
(MAINTENANCE, ownedPaths `src/Targets/XT3_FA_ELL_CYL_REALIZE_END.lean` and
`notes/FIX_XT3_REALIZE_END_ORDER.tex`).

The required fix is written in the session workspace and type-checks:

* `src/Targets/XT3_FA_ELL_CYL_REALIZE_END.lean` (copy in this directory) adds `(hk : 1 ≤ k)`
  to `verify_XT3_FA_ELL_CYL_REALIZE_END` and keeps `:= endRealization`; all imports, namespace,
  quantifiers and conclusion are unchanged.
* `notes/FIX_XT3_REALIZE_END_ORDER.tex` explains the k = 0 obstruction and the fix.
* `vl.sh check --kind SOURCE` PASSED (2690 Lean files).
* `vl.sh check --kind LEAN --path src/Targets/XT3_FA_ELL_CYL_REALIZE_END.lean --stubs-file ...`
  PASSED, job `8ac285ce-f71e-4969-b89e-a14b28fa484e`.
* The stub (`stub_basic.lean` in this directory) only declares `endRealization` with the
  synchronized `(hk : 1 ≤ k)` hypothesis; it is not committed.

## Blocker

Both `vl.sh check --kind CHECK --stubs-file ...` and `vl.sh finish --stubs-file ...` return:

```
400 不合法的请求: 待修复目标卡片 'XT3_FA_ELL_CYL_REALIZE_END' 已作废或无锁定 targetCode
```

Reason: card `XT3_FA_ELL_CYL_REALIZE_END` is in state `CANCELED`
(`unclaimableReason: 任务已终结 (CANCELED)`), although it still has its locked `targetCode`
and `targetPath`.  The acceptance validation rejects every session whose `changedFiles`
contains `src/Targets/XT3_FA_ELL_CYL_REALIZE_END.lean` once that target card is CANCELED.
This is the same limitation documented in
`docs/shared/notes/FIX_HA_HOCOLIM_LOCALLY_COMPACT-handoff.md` (the workaround there was to
leave the target file untouched; that is impossible here because the card's whole task is to
fix the target file).

## What is needed

Either

1. an admin re-opens/re-creates the `XT3_FA_ELL_CYL_REALIZE_END` target card (or resets
   `status` from `CANCELED` to `READY` with the saved locked targetCode), after which the
   target file copy in this directory can be committed by the maintenance card; or
2. an admin/front-end applies `Target_XT3_FA_ELL_CYL_REALIZE_END.lean` to mainline and updates
   the card's locked targetCode directly.

The maintenance card was therefore given up with `OTHER`; no Specs file was modified.
