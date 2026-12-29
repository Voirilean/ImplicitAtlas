# Regular case review

Session 01247c87-834d-486d-b5a9-15d168cc7689 for XT3_STEENROD_EULER_DATA_SIGN_REGULAR_CASE. The owner path is src/ImplicitAtlas/Impl/Full/XP/Completion/SteenrodAndComparison/EulerData/Sign/RegularCase.lean.
The only passing full implementation-module check currently recorded in this
review is f5e4d7bf-7c20-40f8-a4c2-2290d133b564, with the 82 theorem audit
2726ff54-4850-40c2-a3f5-45530181d6ba. Neither is a target check.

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

## Verification boundary
No assertion of the locked theorem, no target integration, and no mathematical
counterexample. All source edits are in the owned module and its note or scratch.
Recheck the latest module and every new theorem's axioms before using them.

