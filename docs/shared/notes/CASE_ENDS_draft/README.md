# XT3_STEENROD_EULER_DATA_HOMOTOPY_CASE_ENDS draft (2026-12-28, stopped for quota)

Files: `<Name>.lean.txt` is module `.../Homotopy/CylinderEnds/<Name>.lean`; `note.tex` is the card note.

State: every module checks except `Basic`. In `Basic`, the single theorem `end_frame`
runs out of its 4000000 heartbeats (reported at lines 252 and 55).
Next step: split `end_frame` into separate lemmas with explicit variables, the natural cut
being at the comment `-- the boundary class`. Do not raise the limit.
`Basic` has not been checked past that point, so errors may remain after the split.

Pitfall met here: `obtain`/`rcases` on an existential or conjunction with these large types
runs without end; use `Exists.elim` and `.1`/`.2`.
