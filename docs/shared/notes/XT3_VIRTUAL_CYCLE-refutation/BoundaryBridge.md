# XT3_VIRTUAL_CYCLE_BOUNDARY: notes on the sign and the bridge (Lemma 5.2.4)

After card FIX_VA_BOUNDARY_SIGN the conclusion of `VA.BoundaryClassStatement` is
`v b' = HA.shiftSign R (d - 1) * w a`, and `SA.LiftedBoundaryStatement` reads
`readForm w v = HA.shiftSign R d • readForm W.y (0, v)`.

## Proved (file `docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/BoundarySign.lean`)

Checked centrally (job 61e19030-132f-4600-a551-1439821a2ceb, only propext,
Classical.choice, Quot.sound).  It is a shared note, not part of the main line:
copy what you need into your own owned path.

* `upK (virtualBd A R h)`: the boundary chains with the differential `+∂`.
  `virtualBoundary = objectwiseShift virtualBd 1` carries `-∂`; `signArrow` /
  `signArrowInv` are the mutually inverse maps `(-1)^q`.
* `square_shift`: a comparison square of the `+∂` complex gives one of
  `virtualBoundary` after precomposing with `(-1)^q`.
* `connecting_up`: assumes `PairSequenceStatement` (conjunct 6).  Read through the
  `+∂` identification, the Čech connecting map is `(-1)^q` times the chain inclusion:
  `CechConnects ... q (cp [y]) (shiftSign R q • cr [r])` whenever the inclusion of
  the boundary cycle `y` is `r`.
* `boundary_class_signed`: the conclusion of Lemma 5.2.4 with the sign, from
  `connecting_up` and the hypothesis `hbridge` below.
* `cechConnects_smul`: `CechConnects` is compatible with scalars.

## Not proved: what the BOUNDARY card still has to supply

1. `hbridge` (stated in `boundary_class_signed`).  For every boundary orientation
   identification `jb` one needs comparisons `cr` (relative virtual chains of `A`,
   degree `d`) and `cp` (`upK (virtualBd A R h)`, degree `d - 1`) with their
   comparison squares, and for each class `a` a cycle `y` of the `+∂` complex with
   inclusion `r` such that `cp [y] = a'` and `v (cr [r]) = w a`.
   A possible route (a proposal, nothing here is checked): compare `virtualBd A`
   with the relative virtual chains of `GA.boundaryAtlas A hb` (both carry `+∂`),
   then compare the two finite formulas of `IsVFCWith`, for `A` and for the
   boundary atlas, on the image of a boundary cycle.
2. Uniqueness of the connecting class.  `BoundaryClassStatement` quantifies over
   every `b` with `CechConnects R S (d - 1) a' b`, while `boundary_class_signed`
   only produces one such `b`.  One has to show that `a'` determines `b`
   (well-definedness of the Čech connecting map).
