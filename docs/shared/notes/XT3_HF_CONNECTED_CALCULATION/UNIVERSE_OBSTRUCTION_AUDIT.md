# `XT3_HF_CONNECTED_CALCULATION` — Machine-Checked Universe Obstruction & Reusable Deliverables Audit

- **Card**: `implicit-atlas:XT3_HF_CONNECTED_CALCULATION` (session `2ab6f256-5881-4b2a-9e71-72bc9897b47c`)
- **Date**: 2026-12-30
- **Machine-checked Lean file**: `docs/shared/notes/XT3_HF_CONNECTED_CALCULATION/UniverseObstructionCheck.lean` (rev `2869`, SHA256 `ffa84a0ae1193e45ed209c426ca9c07e3a3901771070237df2ed5b7c466ec3f8`, remote `LEAN` job `e520a844-dfdf-4460-a151-3ac36cee388c` **PASSED**, 0 sorry, 0 extra axioms, 0 warnings).

---

## 1. Machine-Checked Propagation of `Small.{0} (AN.FloerObstruction 1)` (Zero Auxiliary Hypotheses)

In response to coordination review `#186`, we tested in Lean 4 whether the actual quantifier structure of `HF08ActualCalculation`, `HF08ConnectedArnoldWitness`, `ConnectedCalculationAll`, and `HamiltonianFloer` permits evading `MorseRevisedBReadout.label_complete` (`src/ImplicitAtlas/Impl/Full/HF/MorseEquivariantSubatlas/Atlas.lean:43`) by choosing a different `Z : FA.SimpBase.{0}`, `j`, `v`, or witness.

**Answer: NO — `Small.{0} (AN.FloerObstruction 1)` follows unconditionally in Lean 4 from EVERY ONE of these propositions, with ZERO extra hypotheses (not even `CappedGeometryAll`, `SmallMorseAtlasAll`, or a universal curve family `U'`).**

### Verified Lean Theorems (`UniverseObstructionCheck.lean`, job `e520a844-dfdf-4460-a151-3ac36cee388c` PASSED)

1. **`hf08ActualCalculation_implies_small_FloerObstruction`**:
   - **Premise**: Any 0-dimensional singleton closed symplectic manifold `(X, M)` with `[ChartedSpace (Fin 0 → ℝ) X] [Subsingleton X] [Nonempty X]`, arbitrary universal curve family `U`, arbitrary `(B, D, R, A, orient, charts, x, c, a, J, f)`, and **any** `W : HF08ActualCalculation U B D R A orient charts x c a J f` (with **arbitrary existentially chosen** `W.Z : FA.SimpBase.{0}`, `W.j`, `W.v`, `W.ambient`, `W.revised`, `W.readout`).
   - **Conclusion**: `Small.{0} (AN.FloerObstruction 1)`.
   - **Why arbitrary `W.Z : FA.SimpBase.{0}` cannot evade it**:
     - `HF08ActualCalculation` (`Assembly.lean:128,130`) requires `W.Z : FA.SimpBase.{0}` together with a 0-cell `W.v : W.Z.cell 0`.
     - Because `W.Z` is a simplicial set (`SimpBase`, carrying degeneracy maps `W.Z.map`), `W.v` canonically produces the degenerate 1-simplex
       `σ₁ := W.Z.map W.v (fun _ : Fin 2 => (0 : Fin 1)) monotone_const : W.Z.cell 1`
       whose initial and terminal vertices BOTH equal `W.v` (`W.Z.map_comp` + `W.Z.map_id`).
     - On a singleton 0-dimensional manifold, the constant loop with constant cap defines a genuine capped periodic orbit in `P_H B.disk (B.H (W.j.app 0 W.v)) x`, which via `W.generator (W.j.app 0 W.v)` gives a generator `p₀` at `W.v`.
     - This forms the allowed 1-simplex flow triple `t := ⟨1, σ₁, cast p₀, cast p₀, Or.inl zero_lt_one⟩` (`n = 1 > 0` requires no strict action drop).
     - `W.actual_labels t` + injectivity of `W.capIso` force identical cap labels at vertices `0` and `1` of `W.readout.vertexLabels t`.
     - Hence the stable constant 1-simplex Morse trajectory over `oneMorsePath` (`flowWave`) defines an element `xM` of `MC.MorseSpace J (morseDescentPotential f) 1 (capChangeGroup X) pM qM`, and `W.readout.morse_homeo t (W.readout.autonomous t) (W.readout.rotation_actual t)` maps it into `W.ambient.X.obj t`, proving `W.ambient.X.Supp t` and supplying the top stratum `s := FA.FModule.Strata.top W.ambient.X t hSupp`.
     - Applying `W.readout.label_complete t s` to `mkIdx V` (empty codimension-2 submanifold `D.carrier = ∅`, `r = 1`, `lam = 0`, arbitrary `V : AN.FloerObstruction 1`) yields an injection `AN.FloerObstruction 1 → FA.cornerIndex W.ambient.toFlowCategoryDiagram W.revised.index t s` into `Type 0`, hence `Small.{0} (AN.FloerObstruction 1)`.

2. **`hf08ConnectedArnoldWitness_implies_small_FloerObstruction`**:
   - **Premise**: `Nonempty (HF08ConnectedArnoldWitness M H)` on any 0-dim singleton closed symplectic manifold `M` (zero extra hypotheses; uses `K.calculation K.oriented K.cperiod K.aperiod K.gradient K.smale` at `ε = δ / 2`).
   - **Conclusion**: `Small.{0} (AN.FloerObstruction 1)`.

3. **`connectedCalculationAll_implies_small_FloerObstruction`**:
   - **Premise**: `HamiltonianFloerSplit.ConnectedCalculationAll` (zero extra hypotheses; instantiated at `E0 = Fin 0 → ℝ`, `X0 = PUnit`, `M0`, `H_zero = 0`, `F_zero = id`, `regular_F_zero`).
   - **Conclusion**: `Small.{0} (AN.FloerObstruction 1)`.

4. **`hamiltonianFloer_implies_small_FloerObstruction`**:
   - **Premise**: `HamiltonianFloer` (target of parent card `XT3_HAMILTONIAN_FLOER`, zero extra hypotheses; extracts the unique component of `PUnit` via `HF08ComponentRestrictionData.decomposition`).
   - **Conclusion**: `Small.{0} (AN.FloerObstruction 1)`.

### Precise Scope & Meta-Mathematical Boundary

- **Inside Lean 4's kernel**: The theorems above prove `P → Small.{0} (AN.FloerObstruction 1)` (NOT `P → False`), with zero `sorry`, zero extra axioms, and zero auxiliary hypotheses.
- **Meta-theoretically (Grothendieck-universe model)**: In the standard ZFC + inaccessible-cardinals model of Lean 4 (`Type 0 = V_κ`, `Type 1 = V_λ`), every `a ∈ V_κ` gives a singleton 0-dimensional real vector space `{a} ∈ V_κ` with trivial `Equiv.Perm (Fin 1)` action, defining an element of `AN.FloerObstruction 1` with `carrier = {a}`. Because `a ↦ {a}` is injective on `V_κ`, `|AN.FloerObstruction 1| ≥ κ`, so `Small.{0} (AN.FloerObstruction 1)` is **false** in `V_κ`. Consequently, none of `ConnectedCalculationAll`, `HF08ConnectedArnoldWitness M0 H_zero`, or `HamiltonianFloer` is provable in Lean 4 without universe-collapsing axioms.
- **Note on `ConnectedCalculationStep`**: Its signature is
  `ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis → TrajectoriesAll → SmallMorseAtlasAll → ConnectedCalculationAll`.
  Although `SmallMorseAtlasAll` is separately subject to the `Bm 0 := TwoOrigin` defect (`Refute.lean`, conditional on `r ≥ 1` universal curves + `CappedGeometryAll`), exploiting a premise contradiction via `False.elim` is strictly forbidden; and the genuine target conclusion `ConnectedCalculationAll` (and parent `HamiltonianFloer`) is itself blocked by the unconditional `Small.{0} (AN.FloerObstruction 1)` obstruction above.

---

## 2. Independent Verified Reusable Deliverables Already Completed & Backed Up

None of the following modules depend on `MorseRevisedBReadout.label_complete` or `Bm 0` and all remain 100% reusable once any spec maintenance is resolved:

1. **`Continuation.lean`** (`docs/shared/notes/XT3_HF_CONNECTED_CALCULATION/Continuation.lean`, rev `2804`, `LEAN` job `2ffe5dd9-d783-40fa-9096-da063e1e508e` **PASSED**, 0 sorry, 0 warnings):
   - Proves `hf08ActualContinuation_of_contractibleKan`: from `ContractibleKan Z.toSemiBase` and `DegenerateEdgesTrivial V.descended`, derives `HF08ActualContinuation V w v` for all vertices `w, v`.
2. **`Scaling.lean`** (`docs/shared/notes/XT3_HF_CONNECTED_CALCULATION/Scaling.lean`, rev `2807`, `LEAN` job `06c5bd77-592e-49bc-b9df-5b06e2efc6c5` **PASSED**, 0 sorry, 0 warnings):
   - Proves for all `ε > 0`: `criticalLocus_smallMorse`, `hessian_smallMorse`, `morseIndex_smallMorse`, `isMorse_smallMorse`, `mfderiv_smallMorse`, `gradient_smallMorse`, `scaledGradientFlow`, and `isMorseSmale_scaledGradientFlow`.
3. **`Coordinates.lean`** (`docs/shared/notes/XT3_HF_CONNECTED_CALCULATION/Coordinates.lean`, rev `2876`, SHA256 `a1122efa97a027f8aba46471b3608d147211892ba2106f93a44103c15a5d0892`, `LEAN` job `71aabba4-b078-4d73-b5a7-5f12058edfca` **PASSED**, 0 sorry, 0 warnings):
   - Proves `genericNovikovCoordEquiv`, `hf08OrbitCoordinates_of_model` (`HF08OrbitCoordinates`), and `hf08MorseVertexCoordinates_of_fixed` (`HF08MorseVertexCoordinates`).

---

## 3. Minimal Spec Remediation Note (For Coordinator Reference Only — No Edits Made)

- Direct inspection of all 3 files in `src/ImplicitAtlas/Impl/Full/HF/MorseEquivariantSubatlas/` (`Atlas.lean`, `Basic.lean`, `Partition.lean`) plus `MFNovikovCalculation/Assembly.lean` confirms `label_complete` appears only as field `Atlas.lean:43` of `MorseRevisedBReadout` (not referenced in `InvariantSubatlasInclusion`, `MorseInvariantAtlasStatement`, `SmallMorseInvariantAtlasStatement`, or `HF08ActualCalculation`).
- Removing `label_complete` (or restricting it to a `Type 0`-indexed obstruction family / removing the `Type 1` surjectivity) together with restricting `r : ℕ` to `1 ≤ r` in `Ordinary.MetricFaithful` and `RevisedMetricFaithful` is the exact minimal remediation needed before `XT3_HF_CONNECTED_CALCULATION` and `XT3_HAMILTONIAN_FLOER` can be proved honestly in Lean 4.
