# PATCHCORE handoff (ownedPaths / module-path mismatch)

## Situation

Card `PATCHCORE` ("DM2 光滑图册装配：PatchCore 结构与限制引理") has

* `targetPath`: `src/Targets/PATCHCORE.lean`, whose first line is
  `import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore`
  — i.e. the module is the **file**
  `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Smooth/Assembly/PatchCore.lean`
  (this is also what the card description says: “文件 src/.../Assembly/PatchCore.lean”);
* but `ownedPaths` only contains the **directory prefix**
  `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Smooth/Assembly/PatchCore`.

Writing the required file returns `403 / subStatus 2003`
(“文件路径不在任务拥有范围内”), while files *inside* the directory (e.g.
`.../Assembly/PatchCore/Basic.lean`, module `...Assembly.PatchCore.Basic`) are accepted.
Lake however always looks for the module `...Assembly.PatchCore` at `.../Assembly/PatchCore.lean`,
so `check --kind CHECK` and `finish` fail with

```
error: no such file or directory (error code: 2)
  file: ./././src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredCurveFamilies/Charts/Smooth/Assembly/PatchCore.lean
error: ./././src/Targets/PATCHCORE.lean: bad import 'ImplicitAtlas...Assembly.PatchCore'
```

## Complete proof (already compiled)

The full Lean implementation is in `docs/shared/notes/PATCHCORE-proof.lean`
(namespace `ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore`,
declarations `PatchCore`, `FullPatchCore`, `PatchCore.restrict`,
`fullPatchCore_of_full_on_open`).  It compiles cleanly against the current mainline
(no `sorry`, no extra axioms) — it was verified as `scratch/PatchCoreDraft.lean` and as
`.../Assembly/PatchCore/Basic.lean`.

To finish the card (child `PATCHCORE-IMPL`, which owns the exact file
`src/.../Assembly/PatchCore.lean`), just

1. `vl.sh write --session <SID> src/.../Assembly/PatchCore.lean --from <copy of PATCHCORE-proof.lean>`
2. `vl.sh check --session <SID> --kind CHECK --wait`
3. write `notes/PATCHCORE-IMPL.tex` (a copy of the notes of PATCHCORE is fine) and
   `vl.sh finish --session <SID> --review-file ... --wait`.

## Definitions fixed by the interface (do not change)

`structure PatchCore (g n : ℕ)` with fields, in order:
`toCurveFamilyData : CurveFamilyData g n`,
`centre : toCurveFamilyData.B`,
`G : Type`, `[grp : Group G]`, `[fin : Finite G]`,
`[baseAction : MulAction G toCurveFamilyData.B]`, `[totalAction : MulAction G toCurveFamilyData.T]`,
`actB`, `actT`, `equivariant`, `fix_centre`, `lift`, `transport`, `faithful`.

Definitional projections (abbrevs): `PatchCore.B`, `.T`, `.F`, `.geom`, `.hol`, `.proper`,
`.sections`, `.obj`, `.realise`, `.mark`, `.norm`, `.descent`, `.holNorm`.

`structure FullPatchCore (g n : ℕ)` with `toPatchCore : PatchCore g n` and
`full : ∀ b c, MarkedCurve.Iso (toPatchCore.obj b).val (toPatchCore.obj c).val → ∃! γ : toPatchCore.G, ...`
plus projections `FullPatchCore.B`, `.T`, `.G`, `.centre`, `.obj`, `.realise`, `.F`, `.geom`.

## Paper alignment

Pardon, arXiv:1309.2370v6, Definition 9.2.1(iv) (finite group action on a versal chart; the
definition states the action and the quotient only, without proof) and Deligne–Mumford 1969 §1
Lemma (1.3), (1.4) (finiteness of the automorphism group of a stable curve and finiteness of Isom).
The card is a pure wrapper: transport along
`ImplicitAtlas.Full.DM.Impl.Deformation.restrictData`.
