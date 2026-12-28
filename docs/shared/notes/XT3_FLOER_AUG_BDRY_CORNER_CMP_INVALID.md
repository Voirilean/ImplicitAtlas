# Invalid-statement note: `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_CHAIN_CMP`

Session `9c783057-d8c2-4271-8a6c-7848fcbd1464` (user `Voirilyn`), 2026-12-28.

## Locked target

`src/Targets/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_CHAIN_CMP.lean` asks for
`ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts.SliceFaceComparisonStatement`
(`src/ImplicitAtlas/Specs/Full/FA/AugCornerStepChainParts.lean`, lines 62--133).  Its conclusion is

```lean
ProdCornerRel (c.subB.atlas t u) (c.data.valid t u) c.R
  ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
  (σ • (boundarySlicePair ... ).homologyπ ... ζ1)
  ((boundarySlicePair ... ).homologyπ ... ζ0)
```

which unfolds (`AugCornerStepCornerParts.lean`, `ProdCornerRel` lines 112--135, `CornerSplitRel`
lines 73--93) to the boundary equation

```lean
((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
  + ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
      (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```

with **no unary minus** on the right-hand side.

## Why it is false

The mapping-cone differential in `HA.cone` is
`coneD_apply : (a,b) ↦ (shiftSign 1 • d_A a, u(a) + d_B b)` and `shiftSign_one` gives
`shiftSign 1 = -1` (`Specs/Full/HA/GradedCoefficients.lean`, lines 242--256).  Hence a cone cycle
satisfies `d_B b = -u(a)`.

`HasCornerBdDecomp` (`AugCornerStepParts.lean`, lines 383--421) writes the distinguished-face
component as `W1.1 = σ • pushBdy (W0.2) + rest`.  Since `σ * σ = 1` and `pushBdy` is a chain map
up to its codimension shift, the distinguished-face filling has boundary
`- i0_*(iCycles z0)`, not `+ i0_*(iCycles z0)`.  No hypothesis of the target supplies an
other-face or upper-boundary compensation that flips this sign while keeping the evaluated upper
class fixed.  (The completed sibling theorem `prodCornerRel_unique` shows that two witnesses with
the same first class force the same second class, so a positive witness with the same upper class
would force `2 * [z0] = 0`.)

This is exactly the sign defect already documented for
`XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT`: see
`docs/shared/notes/XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT-refutation/README.md`
(especially Sections 2.2--2.3 and the one-character fix in Section 5) and
`.../SignContradiction.lean` (SHA-256
`31230714373890e2df5a0ccf7c30e0b97e5f39817dc710a7e63c802ca921f5c0`, replayed PASSED in a prior
session).  The machine-checked concrete 2D-corner model over `ℤ` proves
`concrete_2d_corner_neg_holds : CornerSplitRel ℤ ... c1 (-c0)`,
`concrete_2d_corner_pos_false : ¬ CornerSplitRel ℤ ... c1 c0`, and
`two_c0Class_ne_zero : c0 + c0 ≠ 0`; thus the positive relation fails even after allowing all
representative changes inside `CornerSplitRel`.

## Machine-checked implication to the already-invalidated child

The rolled-back split child `XT3_FLOER_AUG_BDRY_CORNER_CMP_FACE_REP` was marked `ERROR` after
three `INVALID_STATEMENT` reports for this same positive-sign requirement.  Using the completed
`UpperSliceRepresentativeStatement`
(`ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainRepresentative.proved`) we
machine-checked in this session (`scratch/Probe.lean`, job
`9f589815-02f1-4780-991a-43929e4a2d9c`, state `PASSED`):

```lean
theorem cmp_implies_face_rep
    (hcmp : SliceFaceComparisonStatement) :
    DistinguishedFaceRepresentativeStatement
```

Hence proving this card would immediately prove the already-invalidated
`DistinguishedFaceRepresentativeStatement` (`AugCornerStepChainComparisonParts.lean`, lines
35--107).  The source of the check is uploaded next to this note as `Probe.lean`.

## Why not a closed machine refutation

A closed Lean proof of `¬ SliceFaceComparisonStatement` would require an inhabitant of
`GeomContext` with a positive-dimensional corner stratum `s0 < s1` (all of
`EquivariantFlowCategoryDiagram`, `EquivariantCornerAtlas`, `EquivariantCoherentOrientation`,
`subB`, `AugmentationData`, and the coherence laws).  No such inhabitant exists in the mainline,
so the concrete chain-level obstruction above cannot be lifted to a closed `¬` term in one
session.  This is the same conclusion recorded in
`.../XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT-refutation/RECHECK-session-a1cfb09b.md`.

## Suggested one-character fix (needs an admin-approved `MAINTENANCE` card)

In `src/ImplicitAtlas/Specs/Full/FA/AugCornerStepCornerParts.lean`, add a unary minus on the
right-hand side of `CornerSplitRel` lines 91--93:

```diff
     ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
-      ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
+      - ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
         (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)
```

This restores `BaseCornerRel` and `ProdCornerRel` to the `HA.cone` convention; the parent
`StepCornerStatement` is unaffected because its two minus signs cancel.
