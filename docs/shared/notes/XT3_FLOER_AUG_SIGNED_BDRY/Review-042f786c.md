# XT3_FLOER_AUG_SIGNED_BDRY

SID 042f786c-bc9b-42cb-936b-57f24a02fb33. The locked target has SHA-256
968bf02ad7aad5998c95a0398997fbf47ff313e15717355e619e53a5a2780936.
The statement of ImplicitAtlas.Full.FA.AugmentedCoherence.augBoundaryExtendSigned
matches its quantified type verbatim. The scratch check uses the same application
with explicit implicit arguments and prints the axioms of both declarations.

Pardon arXiv:1309.2370v6, Def. 7.5.1, equation (7.5.1), Lemma 7.4.9
and the choice of lambda in Proposition 7.5.5 (pp. 65–66).
Scope is the extension at one supported triple for the given pinned data.
The sign on each predecessor and the chosen representative is
(-1)^vdim, with the cone convention (-μ,x). Support of relF only implies
support of X in the direction used by d_bdry. Each use of the induction
hypothesis for closedness uses a single strict step, including both
product factors. The complete induction hypothesis is passed to the
integrated augBoundaryClass. No global choice of a chain system is claimed.

The lifted sum ranges over supported indices, finite by their injection
into strata. Negative face coefficients and positive product coefficients
multiply the same alternating sign. The transport square gives fμ=b.
Degreewise injectivity and db=0 force dμ=0. A representative of the
desired value exists by the original surjections. The comparison gives
μ=μ₀+dw. Adding the coboundary (-dw,fw) keeps the homology class, and
closedness of the corrected representative gives dx=fμ. Empty indices
give the zero lift. Neither the zero ring nor characteristic two requires
a division. In dimensions 0, 1 and -1 the signs are +, - and -.

Only AugBoundarySigned/Main.lean and the card's TeX note are delivered.
The target, specification and child modules remain untouched.

The earlier split reduction was adapted to the released child API. In
particular SignedLift.liftBoundary uses bdry_eq, hat_term and
augArrow_injective instead of duplicating the flag-sum injectivity proof.
SignedLift.correct uses cone_d_inl_inr and cone_cycle. Verified implementation
SHA-256 aa2fe51789867bf371fd3b53488c747f0af8bd8ae443805cc0495bf3f2c37c7b.
LEAN job 36a3fbb2-5e0b-428b-ab7a-6ecbd438f79d passed scratch/Audit.lean
(SHA-256 c42454f8090da0879a18a6f3c48ca7caa6aaca050196663e79396384935dce2a).
Both #print axioms results list propext, Classical.choice and Quot.sound.
No warnings in the delivered module. The shared draft Alternative-042f786c.lean
matches this implementation.
