# XT3_STEENROD_EULER_DATA_SIGN_REGULAR_CASE

The result in EulerData.Sign.RegularCase.proved has the original type
SectionSignRegularCase. The source is Pardon arXiv:1309.2370v6,
Lemma 5.2.6, Definition 5.3.1 and Proposition 5.3.4. The paper leaves the
last calculation to elementary duality. 对于阶梯复形与半空间代表元之间的具体链级比较，未找到直接文献出处，采用自研路线。
The corresponding lemmas are proved in the owned module.

## Scope and quantifiers

The witness regularSign n r is stairSign (n-r) times crossSign r (n-r).
Both factors are integer units. The latter uses the integral standard
cross product and a proof of transfer to every coefficient ring. Its
construction precedes the ring, bundle, section, atlas, chosen frame
and comparison data of the theorem. The original comparison maps b, q,
Φ and θ remain arbitrary. No condition on the characteristic of the
ring or orientability of the base or the bundle enters the proof.
The theorem is for regular sections. It does not regularize an
arbitrary section.

## Checks on the comparison

* The regular empty chart covers the zero locus even for an infinite
  original index type. A negative virtual dimension forces the zero set
  to be empty. The empty proof also covers all nonnegative dimensions.
* Ordinary H0 generators give a spanning family under the actual
  comparison square. The trace sends each generator to one. The use of
  the observation line is through its given basis and the trace formula.
* The last face projects to the preceding simplex. Every other face
  misses the required support. The vertical sign and the last horizontal
  face give the staircase recurrence. The zero-dimensional staircase
  consists of a single vertex. The cross-product argument includes rank
  zero with the same empty-obstruction computation.
* The compact collar and exterior are necessary. Off the distinguished
  tuple the normalized cochain is zero. At the anchor the coefficient is
  read at f(0), while the puncture is at f(v₀). A uniform secant estimate
  allows these two centers to differ. Pulling back from the chosen split
  chart gives the test-first cup order. The normal-first frame comparison
  uses the block reindexing and the singular cross product.
* The marked open together with the complement of X in V is exactly
  the complement of the point in V.
  Excision enlarges the domain for the singleton support, and injectivity
  on support X checks the compact image. The arbitrary-chart condition is
  discharged via the tangent transition, its orientation action and
  excision. Uniqueness of the graph removes the dependence on the smaller
  neighborhood and the chosen test extension.
* The point normalization used by the earlier linear reduction is proved
  by point_normal. No trace equality, point normalization or choice of
  uniform sign is an extra assumption of the final declaration.

## Verification

Implementation SHA-256 c09cdd9bf310c83042cd5a92ea876c165a5a924821587c84d9089b270cb3d63f.
The original target has SHA-256 7a0a657c51bb0491aa238d33693bf662dd6cd16f061a602bb47e9287435ea3f5.
The implementation and the card note are the only production changes.

Diagnostic cd0edca3-3b37-47f8-897b-bb49c8b44946 recorded the successful
build of the complete RegularCase module. Its separate scratch file of
469 repeated axiom queries hit the 1200-second job limit, so this run
is not a completed audit. The focused check below tests the original
type and queries the axioms of the entire proof via its top declaration
and of three key helper theorems.

LEAN scratch/Exact.lean, job 07b0e639-4f20-4820-9fc6-f7d09b188813,
PASSED with a 219407-byte log. The example at the original
ImplicitAtlas.Full.SA.SectionSignRegularCase type compiles directly from
proved. All four queries (proved, point_normal, stair_coefficient,
point_on_graph) returned propext, Classical.choice and Quot.sound.
The 562 warning entries were in dependencies. The owned implementation
and Exact.lean had no warning or error. The source contains no proof
placeholders or additional axioms. The exact implementation and note
are archived in docs/shared/notes/XT3_STEENROD_EULER_DATA_SIGN_REGULAR_CASE/
as RegularCase-07b0e639.lean and note-07b0e639.tex.

