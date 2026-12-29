# Recheck of the fixed-neck bridge counterexample (session bbb47993)

Card `XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_BRIDGE`; locked spec
`FloerPathKersProjectionBridge` SHA256 `2ca1487be521db334aa20039178fba040d50411708955e0cbf3b6bc51202a8b4`,
target file SHA256 `08dcdff44e89aad17df1c2c4e0534e80f0fc70ab5b7b569a997033057c6b2ce2`.

The paper counterexample and the two local Lean diagnostics in this directory
(`README.md`, `Obstruction.lean`, `Torus.lean`) were re-checked in the fresh
session `bbb47993-3476-4f4e-a377-2476b566d13f` on the current mainline:

- `scratch/Obstruction.lean` (220 lines) — `vl.sh check --kind LEAN` job
  `a7daa678-0499-4cc8-825c-7c2d22d3e2d5` PASSED (11.2 s, axioms only
  `[propext, Classical.choice, Quot.sound]`). This includes
  `FixedNeck.sign_obstruction`, `projection_scalar`, `opposite_projections`,
  `cut_identity`, `pairing_density`, `pairing_vanish`, `pairing_neg`.
- `scratch/Torus.lean` (1613 lines) — `vl.sh check --kind LEAN` job
  `a3254ea3-e1cc-4d04-8bb7-1388a4413f2f` PASSED (51.2 s; axioms only
  `[propext, Classical.choice, Quot.sound]`). Provides
  `FixedNeckTorus.orbit_bijective` and `FixedNeckTorus.torus_model`.

Conclusion unchanged: the fixed-neck-length target is false.  The auxiliary
column is placed after fixing `L`; at the two ends the actual orthogonal
projection scalar is `(1 + b^2 B) / (1 + b^2 C)` with `B < 0`, taking signs
`3/4` and `-3` at `b = a` and `b = 4a`, so no continuous bijective
`FloerGluingKernelFamily` can exist (intermediate value theorem, even allowing
all intermediate stabilizations to vary).  The full assembly of the concrete
torus instance into a Lean proof of `¬ FloerPathKersProjectionBridge` remains a
paper argument; the two checked files are its formalized local ingredients.

Suggested repair: restore the parent quantifier order
`∃ L_ker ≥ g.L_geom, ∀ L ≥ L_ker, ...` after `g, U₁, U₂` (or add a support
avoidance hypothesis on `U₁,U₂` relative to the tube and the fixed neck).
