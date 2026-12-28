# Recheck of the sign refutation for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT`

Session `a1cfb09b-a4fd-44a0-b07f-edf7c4e7b1db` (user Voirilyn), 2026-12-28 ~13:09 UTC.

## What was checked

1. Re-read the locked target `src/Targets/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT.lean`
   and the immutable spec `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`.
2. Confirmed that the defect reported earlier is still present in the current mainline:
   `CornerSplitRel` (spec lines 73-93), equation lines 91-93, still requires
   `d a = + (i0)_* (iCycles z0)` (no unary minus on the right-hand side).
   `BaseCornerRel` is lines 95-110; `StepCornerOrientStatement` is lines 172-205;
   `StepCornerChainStatement` is lines 207-293.
3. Replayed the machine-checked refutation file
   `docs/shared/notes/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT-refutation/SignContradiction.lean`
   (byte-identical, SHA-256 `31230714373890e2df5a0ccf7c30e0b97e5f39817dc710a7e63c802ca921f5c0`)
   in this session as `scratch/SignContradiction.lean`:
   job `ded46b06-b701-4be5-aebc-d2da61fba578` → state `PASSED`.
   `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for
   `baseCornerRel_relief_two_torsion`, `concrete_2d_corner_neg_holds`,
   `concrete_2d_corner_pos_false`.

## Conclusion

`StepCornerOrientStatement` (and `StepCornerChainStatement`) is false as stated for any
coefficient ring with `2 ≠ 0` (e.g. `R = ℤ`): the `+` sign in `CornerSplitRel` makes
`BaseCornerRel ... c1 c0` force `c0 + c0 = 0` on relief-cycle boundary classes, while the
concrete 2D corner `[0, ∞)^2` over `ℤ` has `c0 + c0 ≠ 0` and satisfies the hypotheses
(`concrete_2d_corner_pos_false`, `two_c0Class_ne_zero`).

A full `¬ StepCornerOrientStatement` proof in Lean would require constructing a concrete
`GeomContext` model of the 2D corner (all of `EquivariantFlowCategoryDiagram`,
`EquivariantCornerAtlas`, `EquivariantCoherentOrientation`, `AugmentationData`), which is
far beyond a single session; the project has no existing `GeomContext` inhabitant.
Therefore this session reports `INVALID_STATEMENT` with the machine-checked obstruction.

## Suggested one-character fix (for an admin-approved `MAINTENANCE` card)

In `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`, lines 91-93, add a
unary minus on the right-hand side of the `CornerSplitRel` boundary equation:

```diff
     ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
-      ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
+      - ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
         (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```
