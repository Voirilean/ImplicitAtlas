# XT3_VIRTUAL_CYCLE_COMPARE: parent assembly draft

`Assembly.lean` proves the parent goal from the two sub-card statements taken as hypotheses
(`hA` = XT3_VIRTUAL_CYCLE_COMPARE_SLICE, `hB` = XT3_VIRTUAL_CYCLE_COMPARE_ABS).
It passed a single-file check on the server (job 2a272967-e6f2-4a26-8687-b23b1072600e, state PASSED).

To finish the parent once both sub-cards are integrated: move the content into
`src/ImplicitAtlas/Impl/Full/XP/Completion/VirtualCycle/Compare/Basic.lean`, import the two
sub-card modules, and replace the hypotheses by their `proved` theorems.

Already integrated and reused by the draft: `AbsoluteRelative.proved` (pureComparison),
`PartialPurity.proved`, `PartialOrientation.proved` (zeroth partial complexes),
`UniversalFunctional.atlas_identification` (relative identification, unique);
the relative normalized gluing repeats the construction inside that proof.
