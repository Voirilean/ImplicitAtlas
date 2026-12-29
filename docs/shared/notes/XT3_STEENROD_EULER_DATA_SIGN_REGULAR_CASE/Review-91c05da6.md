# Regular case review

Session 01247c87-834d-486d-b5a9-15d168cc7689 for XT3_STEENROD_EULER_DATA_SIGN_REGULAR_CASE. The owner path is src/ImplicitAtlas/Impl/Full/XP/Completion/SteenrodAndComparison/EulerData/Sign/RegularCase.lean.
Verified snapshots are recorded below. All are LEAN checks. The locked
target has not been submitted.

## Contract and scope
The target demands an existential sign as a function of dimensions only,
quantified before the ring, section, atlas and choices of frames. Work must
leave the binders in SectionEulerSignReduction and SectionEuler unchanged.
Do not use existence of a trace as an arbitrary choice of its normalization.
In particular the arbitrary test neighbourhood U need not be contained in a
trivializing chart. The original index type may be infinite, so use the empty
finite subatlas via regularity. A surjective derivative forces r ≤ n at a zero,
but X empty does not force that inequality. The empty proof works in every
degree. Degree p=0 needs its own argument for an open Čech primitive.
No division by a ring element, assumption of a field, basis of a globally
oriented bundle, or global triviality of E is justified.

## Checks against the paper
Pardon Lemma 5.2.6 describes the H0 augmentation. In the empty-index model
the ordinary equivalence, point span and trace formula implement this directly.
Proposition 5.3.4 still requires the final duality calculation. The compact
comparison in VA.OrientedComparison, lines 497–500, is expressed by a witness
after truncating the singular diagram. Its pointwise diagonal formula at
lines 318–336 uses the singular cross product. In SA.SectionEuler, lines
185–224, the normal factor precedes the tangent factor in the canonical
frame test. At lines 56–70 the cup order is test then Euler. In contrast,
lines 86–104 test a point class in *every* translated base chart via
the specified half-space determinant. This mismatch in models is precisely
where a uniform sign must be computed. Equality of supports, equality of
restricted tests and a choice of sign for a fixed ring are all insufficient.

## Local computation

A compact cover inside an open chart can isolate the top overlap at zero.
Its core lies in the nonpositive orthant, and the positive labels start
at the coordinate hyperplanes through zero. The test point is the first
vertex of the standard simplex. It is at coordinate -1 in each direction.
The negative labels start at -2, so all labels lie strictly to the correct
side of the test hyperplanes. The exterior misses the core, and the
outer pieces miss all the chains. At p = 0 the prefix is just the
first vertex and there are no intermediate columns. The verified singular staircase
coefficient is +1 then. It computes the incidence
sign of the staircase only. Even at r = 0 the frame/trivialization and
comparison still have to be used.

## Chain checks

The overlap with an extra non-prefix positive index forces the
corresponding separating functional to be nonpositive. On the old
simplex this functional is one. The other extra pieces are either
external or at coordinate at most -2, whereas the simplex is in the
unit box. This is why no extra Čech terms survive. The final face is
the preceding simplex and the other faces are disjoint from the
prescribed support. Column k contributes vertical sign (-1)^k and
the last face has sign (-1)^(k+1). With coefficient -ε_k their
product contributes +ε_k. The horizontal incidence sign then sends
-ε_k to -ε_(k+1). This fixes ε_p=(-1)^(p(p+1)/2) without
division by 2 in the coefficient ring. At p=0 only the two equal
endpoints of the boundary identity remain.

The total differential after coefficient change and connective
truncation is checked on the actual cochains, using naturality and
linearity. Injectivity of the zero-complex inclusion is proved from
the truncation map on degree-zero homology. A lift of a cocycle
supported on internal degree zero is unique. No untruncated inverse
to the truncation is used.

## Local representatives and remaining verification

The calculation now applies to the actual empty-index compact presheaf.
The degree-zero component of the offset map has no sign. The proof via
ordinary_chain and dual_of_chain works with any basis b and the specified
comparison q. The scalar in the representative is not assumed to be a unit
or silently set to one. The compact top entry is read through the
zero-complex inclusion, not by projecting an arbitrary chain to homology.

The open relative cocycle uses an anchor disjoint from the exterior and
only restricts a section given on the anchor. Its compact refinement reads
the top labels in increasing order, yielding the identity matrix, whereas
every other top subset has weight zero. This works also for p = 0.
For any prescribed Φ, stairPhi suffices once the orientation coefficient
matches the section germ at the singleton top intersection. This is the
point f(0), which need not be f(v₀), the support of the open class.

One must still evaluate the normalized coefficient with the prescribed
orientation identification j and local product condition of the canonical
frame. A neighborhood test on the base must realize that section germ and
the normal Euler pairing. Account for the reversal of factor order between
the frame product and the cup. The target needs a sign uniform in all
data and point tests in every base chart. The current results impose no
added hypothesis on the locked target. No counterexample is established.

## Verified snapshot

RegularCase-4af09fbc.lean is the full draft, 5667 lines, 279345 bytes,
SHA-256 d62849042aa40ce89806c26522303ba8c5fae53189a348c1900affb84ceade8c.
LEAN job 4af09fbc-2055-42e2-a8b9-15a4d16308eb passed scratch/Audit.lean
importing the owner module. Session log job-4af09fbc-2055-42e2-a8b9-15a4d16308eb.log
has 227456 bytes. There were dependency warnings and no warning on this
module. Of 220 theorem audit results, 212 used propext, Classical.choice
and Quot.sound, seven used propext and Quot.sound, rank_val used none.
The corresponding explanatory note is note-4af09fbc.tex.
This was not a target or finish check.

## Extended snapshot with explicit compact and open comparisons

RegularCase-91c05da6.lean, 6759 lines and 330171 bytes,
SHA-256 11565fb73bc37050e2c6786c23881b181720a27f5018757b49c3a3c2fc2d5516.
LEAN job 91c05da6-80e6-4c91-8010-eafc2b23cc31 passed scratch/Audit.lean
importing the owner module. Session log job-91c05da6-80e6-4c91-8010-eafc2b23cc31.log
has 263569 bytes. Dependency warnings only. Of 273 theorem audit
results, 260 used propext, Classical.choice and Quot.sound, eleven
used propext and Quot.sound, one used propext and rank_val used none.
The corresponding explanatory note is note-91c05da6.tex.
This was a module audit. The local frame, ambient cup product and
uniform sign still require proof.

