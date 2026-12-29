# XT3_FLOER_AUG_PROD_NATURAL, SID 5f7a2aa0, intermediate draft

The shared files named Module-5f7a2aa0.lean are session drafts for the same-named modules under ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural. No change to the target or other cards. Do not treat this directory as an integration.

* The remote LEAN job 215adc43-0887-4e3c-b68f-8cf258952178 passed Obs.lean (SHA f37783141fbe04cfc89683cb71872298db5fd81d73c1b91bdbb9aca686257294, log 79506 bytes). It proves the entire obstruction conjunct by ProdNatural.obstruction. Files in that dependency cone are Pair, Tree, Cycle, Merge, Indices, Match, Assembly, Coeff, ObsQ, Eval, ObsSquare, Obs.
* ProductCoherent has a complete working draft through Main but is unverified. 3d965e99-5555-4879-80cd-b093bca755d0 and f36e7b02-627d-4722-a128-56312055abb7 exhausted the 600 s runtime limit. The first issue was resolved by separately converting single vector multiplication operations in Eval. Remaining compilation time is being isolated around the relative partial product and transport by productSupport_fullSupport. No counterexample found.
* The signed comparison uses compareTyped and square_geom in vertex_square. PushOp is degree changing on each summand, without extra sign. The lattice path sign from ezMap_in uses the first unshifted total input degree and second flag length. In full_sign these and the product sign absorb exactly the cycle interchange. All new maps specify chain-level evaluations, with no extra assumptions on the data.
* Locked target SHA 0843d7d53d63c43f4ce7d348acbaf8d03eadd9d351d18e662d12369108a98667. Source text docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt SHA 1e45581d63924541f97397d80c875e2e6fd22ba9ad2b3c4085bb19a337a52735, lines 2209–2222 and 2491–2553.

## Additional verification and revisions
- Job 7341158f-7e48-47a9-aafe-4c6ed1e2dd32 (280468-byte log, cancelled after two module failures) recorded Built for Support, Incl, Step, Geometry and the obstruction dependency cone, including edits restricting section variables in helper lemmas. It did not pass Main. Job 7bf47c62-9451-449d-947d-8ccce58fb306 identified an unresolved Fintype in Flag, now fixed.
- Job 872cdfad-74ee-4df6-83bd-3e214dbfb3a3 (276073-byte log) built Flag and Place but reached RESOURCE_FAILED, 'Job runtime limit exceeded' at 601993 ms in ExteriorFlag. The next version factors the EZ lattice path via arbitrary diagrams in Route and separates the regraded raw product (CrossEval) from the relative-chain coordinate argument (PartialCross). These parts still require verification. Job 6893c149-9803-4264-a8b7-962d071c273a was started on Main. Shared drafts for these changes through revision 2142.

## Partial product and geometry checked

Remote LEAN job 35c3fefa-4083-42ce-83d8-3a4cea207883, log 286413 bytes,
completed with FAILED (Route.lean and Vertex.lean). It records Built for
CrossAt, CrossEval and PartialCross, after converting a general map in
the abstract before introducing the specific composite. It also records
Built for Chart, Comm (including square_geom), Flag, Place. Shared sources
of these verified modules are the corresponding drafts through revision
2156. This resolves the previously observed PartialCross timeout. The
generic Route implementation from job 1c00ab58-4caa-4e79-a4fc-3bd73df1e7a7
built route_diagram but did not yet include route_for. That job reached
the runtime limit and did not certify ExteriorFlag. A separate more
abstract route_for now reduces the action of an induced product on strict
flags to a single application in ExteriorFlag.

## Vertex and flag calculations

* f5dafb0d-96cd-402e-bf63-62c6d6b0e0a2, 280602 bytes, Built Route and Slot. Cancelled after the Vertex.lean diagnostic, Lean exit 1. Reversing TensorProduct.smul_tmul' proved step_smul (Vertex Built on subsequent job 9da66580-9cd3-43cd-98ea-2855288d5623). The latter job also found a 750000 heartbeat timeout at VertexEval.lean line 47.
* 9ac492f2-bbf7-4934-a9d8-4848f576c937, 276920 bytes, Built GrowSigned, Route, Flag, Place, Slot, RelFlags, VertexEval, Degrees. VertexEval solved with an explicit exterior input and a separate grow_signed lemma. Cancelled after explicit Lake ✖ on VertexSquare with no further diagnostic text, no successful integration. Near the top of this file the earlier checkpoint on the obstruction half remains valid.
* Next version isolates VertexSquare, replacing the dependent existential eliminations with choose_spec and spelling out the shifted degree equalities. In the other branch, RelEval makes the partial morphism evaluation explicit before specializing to the exterior product. These are unverified revisions through shared revision 2199. All draft paths are relative to this card's own implementation directory. Every file name removes the suffix -5f7a2aa0 before the extension on restoration.

## Cost of concrete specialization

748a7a9a-ec29-42d9-8ebe-4b1917fb472d (291718 bytes) exposed missing explicit A in dim_product. This is repaired. acf6dee0-51e2-43e8-8c7d-4a43d39a40e6 (276483 bytes) exhausted 4000000 heartbeats in whnf on the combined vertex_square proof. 7b18017b-c99d-4d6d-8f13-89d9fe8e4c96 has built RelEval and has not yet verified the remainder of the external product branch. Revisions 2214–2219 contain pending unverified modular replacements, named Next-<file>-5f7a2aa0.lean. Their intended module names are as follows. RelayNew → Relay, chains3 → VertexChains, vs3 → VertexSquare, flagEval → FlagEval, fullarrow → FullArrow, ext7 → ExteriorFlag. Keep the other modules and the exact target unchanged. The purpose is to transport the five evaluated expressions with an abstract linear lemma and separate ordinary degree arithmetic, and to isolate support change from the lattice-path equality.

## Verified signed vertex square

Remote LEAN job 97ceceb1-f4fb-4159-8296-c2527cb6a7d9 on VertexSquare.lean
(SHA-256 c50a7a2d66825a18b93dcb35e7216a44f8ecdb8c78fd46fcc90667d8ff80667e)
passed, 279003-byte original log, status=0/SUCCESS, no warnings in
Prod/Natural. This covers the simultaneous four endpoint changes on every
partial product vertex, the signed comparison with all three added
cycles and zero inputs above the regrading range. Relay and VertexChains
are included. Their shared copies are revisions 2231–2233, replacing
the previous tentative drafts Next-*. The 7b18017b job ended in
RESOURCE_FAILED after 1200s. Revisions 2234–2236 separate the specialization
of the relative exterior product into a predicate and its explicit arrows.
The total complex and finish still need verification.

## Relative tensor evaluation

Check 380acfc0-8144-4cab-ae13-1c5c60a6dbbb (276463 bytes) built FlagEval
and check e6305be8-85ce-4dd0-9a88-fe4c79be779e (277861 bytes) built
FullTerm. Both ended RESOURCE_FAILED (1200s server limit), not PASSED.
The next revision packages the full-support partial product as one
morphism in RawCross and uses this same morphism to evaluate both the
vertex formula and each component of the flag expansion. Earlier
verified RawCross and CrossEval are backed up separately as
RawCrossVertex and CrossEvalVertex for restoration of the previous
vertex-only test version.

## Full-support specialization passed

Check 69243681-58d9-43fc-86c5-097b261d428e passed FullArrow.lean
(SHA-256 f0a5478198fd055705ae7d43345818abb6be127cd5b493bcc70884305e2c6372)
with the revised RawCross and PartialTerm. Original log 278193 bytes,
service runtime 2min 8.322s, status=0/SUCCESS, no warnings in Prod/Natural.
The next job 6069e7d5-a42b-4e6d-8afe-1be192626c54 checks the revised Main
and all 49 reachable implementation modules including TotalExt.
Neither the locked verification theorem nor the full finish is claimed here.

## Main check restart

Job 6069e7d5-a42b-4e6d-8afe-1be192626c54 was requeued by the server
for attempt 2 with the reason "Central server restarted during execution".
The first 277907 bytes were saved separately in the session scratch as
attempt1-6069e7d5.log. Both attempts reached 7142/7146, including the
revised VertexSquare, ExteriorFlag and TotalExt; these are build records
only. Component, ProductFlags, FlagsSquare and Main had not yet been verified
when this entry was written. Proof-5f7a2aa0.tex is the draft for the card notes.

Attempt 2 of 6069e7d5 finished RESOURCE_FAILED (1200058 ms, exit 124, Job
runtime limit exceeded). Its combined log is 557887 bytes. There was no
diagnostic giving a Lean line number. Next revision replaces Component and
ProductFlags, separating out GrowPlace, Landing, GrowRoute, Expand, ShiftEval,
Factor and Unshifted. These revised modules still require verification.

3bb7f2ff-98a5-434a-b068-53270b2ef7cb built ShiftEval, GrowPlace, Landing,
GrowRoute and Factor (279379 bytes, RESOURCE_FAILED at 1200151 ms).
In the next draft Placed removes the two input endpoint casts before
specializing to the flow diagram. Expand and Component use an elementary
degree equality independent of the diagram. These three are unverified.

1947c199-fbff-44c4-a6a5-57e82a42fc25 (281769 bytes, exit 1) built
Placed, Expand and Component with the generic input formula, with one
unnecessary-sequence warning on Component. The remaining whnf timeout in
Unshifted.lean:39:2 at 750000 heartbeats concerned the cast and scalar
action on the composite. The next draft addresses this using factor_at
and scale_flags, and replaces the unnecessary tactic sequence.

3813e3cb-ae94-41cb-b5c5-585e7618a4f5, c0769e14-d54a-45c1-955a-d8a6ebd5e1fa
and 5dab4ad0-e2ca-45ad-b197-2cca2eb63367 (exit 1) isolated the problem to
different presentations of relV inside the composition of linear maps.
In job 79d5e34f-f165-4a9e-815d-633265bc38f4, Scaled built after normalizing
both sides with dsimp only [relV]. No additional assumption is needed.
The previous Component warning was removed in this chain of builds.

79d5e34f finished with exit 1 at ProductFlags.lean:36:8, isDefEq exceeded
750000 heartbeats. Unshifted built successfully. The next revision unfolds
prodComp and relTerm before specializing the shift map and explicitly
supplies the endpoint maps to product_flags in FlagsSquare.

e2af0ebc and 81068a7f reached ProductFlags after applying shifted_apply,
with a timeout comparing the two versions of the path sum under differently
presented output degrees. PathSum makes this single sum independent of
the shift presentation. It is unfolded at the per-path comparison only.

## Path expansion and naturality

03c72c8b-235a-41c0-b85c-32cbd82b6b78 passed ProductFlags.lean (SHA-256
210981bf9253f1581999f356c02b4f0632899d4ad540d3a6659ae1de054b9e29)
in 1min 25.428s, 276362 bytes, status=0/SUCCESS, no warnings in this card.
d6e6c7c3-2b3f-4295-82e7-3c1098704574 found implicit flag endpoints in
FlagsSquare.lean:56. Job 278f034b-f836-4e48-b801-4a0d9c113727 built
FlagsSquare.lean after making the indices Fin.last p and Fin.last q
explicit. The remaining final application of the direct sum argument
is in Main.

278f034b ended FAILED at Main.lean:22:77, 1000000 heartbeats in whnf
(log 276681 bytes). The new version isolates the extensionality of maps
on the relative terms and the tensor product action in RelExt.
