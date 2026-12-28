# Recheck of the sign obstruction for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_CHAIN_CMP`

Session `a091be87-cb5a-4d19-8e6f-3a480f386fb9` (user `Voirilyn`), 2026-12-28 ~23:32 UTC.

## What was checked

1. Current mainline `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`
   (sha256 `236a4cea5fd966db4cf7bf5d7aa47c736df4999dd4fd2197a7f89ee31c0db954`)
   still has the **positive** boundary sign in `CornerSplitRel`, lines 91--93:

   ```lean
   ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
     ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
       (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
   ```

2. `SliceFaceComparisonStatement` (`src/ImplicitAtlas/Specs/Full/FA/AugCornerStepChainParts.lean`,
   lines 62--133) concludes
   `ProdCornerRel ... (σ • [ζ1]) [ζ0]`, and `ProdCornerRel` (`AugCornerStepCornerParts.lean`,
   lines 112--135) is `CornerSplitRel`, so the same positive-sign equation is required.

3. Replayed `docs/shared/notes/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT-refutation/SignContradiction.lean`
   in this session as `scratch/SignContradiction.lean`
   (sha256 `31230714373890e2df5a0ccf7c30e0b97e5f39817dc710a7e63c802ca921f5c0`):

   - job `701dc343-621c-4f41-b442-5530513bb46d` -> state `PASSED`
     (30.7s, no `sorry`; `#print axioms` reports only
     `[propext, Classical.choice, Quot.sound]` for
     `baseCornerRel_relief_two_torsion`, `concrete_2d_corner_neg_holds`,
     `concrete_2d_corner_pos_false`).
   - Hence on the concrete 2D corner `[0,∞)^2` over `ℤ`,
     `CornerSplitRel` holds for `(c1, -c0)` but fails for `(c1, c0)`, while
     `c0 + c0 ≠ 0`.

4. Replayed the implication probe in this session as `scratch/Probe.lean`
   (sha256 `d1dcc0d6ce83b6a4694a82d9afe3b93779d89f98e0d12a986f3db621a09f0dce`):

   - job `2434d4af-4676-4608-aaf3-529929a39292` -> state `PASSED`
     (16.8s).
   - It proves, using the completed
     `StepCornerChainRepresentative.proved` (`UpperSliceRepresentativeStatement`),
     that `SliceFaceComparisonStatement` implies
     `DistinguishedFaceRepresentativeStatement`.  That child card
     (`XT3_FLOER_AUG_BDRY_CORNER_CMP_FACE_REP`) was already invalidated with
     `ERROR` after three `INVALID_STATEMENT` reports for the same positive-sign
     defect.

5. `HasCornerBdDecomp` (`AugCornerStepParts.lean`, lines 383--421) writes the
   distinguished-face summand as `σ • pushBdy(W0.2) + rest`; the mapping-cone
   differential `HA.coneD_apply` gives `d W0.2 = -i0_*(iCycles W0.1)`.  The
   target supplies no other-face or upper-boundary compensation, so the
   required positive `ProdCornerRel` cannot be produced.

## Conclusion

`SliceFaceComparisonStatement` is false for the same missing-minus defect that
already invalidated `XT3_FLOER_AUG_BDRY_CORNER_CMP_FACE_REP` and
`XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT`.  This session reports
`INVALID_STATEMENT`.

A closed Lean proof of `¬ SliceFaceComparisonStatement` would require a
`GeomContext` inhabitant with a positive-dimensional corner stratum `s0 < s1`
(plus all hypotheses of the statement); none exists in mainline, so the
concrete chain-level obstruction is the strongest machine-checked evidence
obtainable in a session.

## Suggested one-character fix (admin-approved `MAINTENANCE` card)

In `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`, lines 91--93,
add a unary minus on the right-hand side of the `CornerSplitRel` equation:

```diff
      ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
-       ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
+       - ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
          (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```
