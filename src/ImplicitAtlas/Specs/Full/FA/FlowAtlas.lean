import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowCategory
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Specs.Full.FA.CoherentOrientation

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.2
(pp. 54–57): Definitions 7.2.1, 7.2.4 and 7.2.6 — the flow atlas package of the `FA` layer.
Card FA03 (SPEC, hub card). This file is the single entry point of the package: by transitive
import it re-exports all definitions and statements delivered by the three sub-cards

* FA03A `Specs/Full/FA/FlowCategory.lean`: Definition 7.2.1 — flow category diagrams `X/Z•`
  over a semisimplicial base (`FlowCategoryDiagram`: compact Hausdorff spaces `X(σ,p,q)`,
  empty on non-admissible triples, finite strata posets `S_X(σ,p,q)`, products and inner faces
  onto the closed strata, the finiteness properties (iv)–(v) `flowFiniteness`, pullbacks, and the
  `H`-equivariant versions `GeneratorAction`, `EquivariantFlowCategoryDiagram`,
  `CornerAtlas.PullbackStatement`-style statements);
* FA03B `Specs/Full/FA/CornerAtlas.lean`: Definition 7.2.4 — corner atlases (`CornerAtlas`:
  the §6 implicit atlases with boundary on the closed strata `CornerSpace D t s`, virtual
  dimension `t.vdim − codim`, boolean-interval non-negative quadrant local models, orientation
  data, the seed identifications of product / face / strata, `PullbackStatement`, and
  `EquivariantCornerAtlas`);
* FA03C `Specs/Full/FA/CoherentOrientation.lean`: Definition 7.2.6 — coherent orientations
  (`CoherentOrientation`, (7.2.2)–(7.2.9), the sign `paritySign`, the `H`-equivariant version
  `EquivariantCoherentOrientation`, and `CoherentOrientation.PullbackStatement`).

On top of the re-export this file fixes the three sign-level definitions of the locked target of
FA03: `flowSign` (the sign `(−1)^{k+gr(p)}` of (7.2.4)–(7.2.5)), `productOrientation` (the
product law (7.2.4) as a relation in an abelian group) and `faceOrientation` (the face law
(7.2.5): the inner face carries one more minus sign than the product). Nothing is assumed.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- The sign `(−1)^{k+g}` for a factor position `k ∈ ℕ` (the index of the vertex of a flow
triple at which a product (7.2.2) or a face (7.2.3) is taken) and a degree `g ∈ ℤ` (the grade
`gr(p)` of the source generator): this is the sign `(−1)^{k+gr(p)}` of (7.2.4)–(7.2.5) in
Definition 7.2.6. It takes values in `ℤ` so that it acts by `•` on every abelian group, in
particular on the orientation lines `o_{X(σ,p,q)}` of `CornerAtlas.CoherentOrientation`.
It is `paritySign ((k : ℤ) + g)` (FA03C) by definition, see
`Impl/Full/FA/FlowAtlas/Basic.lean`. -/
def flowSign (k : ℕ) (g : ℤ) : ℤ := if ((k : ℤ) + g) % 2 = 0 then 1 else -1

/-- The product orientation law (7.2.4) at the level of an abelian group `A` (e.g. the
orientation lines of `CornerAtlas.CoherentOrientation`): the product `x` of the orientations of
the two factors `X(σ|[0,k],p,q)` and `X(σ|[k,n],q,r)` equals `(−1)^{k+gr(p)}` times the
boundary orientation `y` of the product stratum, `x = (−1)^{k+g} • y`. -/
def productOrientation {A : Type} [AddCommGroup A] (k : ℕ) (g : ℤ) (x y : A) : Prop :=
  x = flowSign k g • y

/-- The face orientation law (7.2.5) at the level of an abelian group `A`: the orientation `x`
of the inner face `X(σ|[0,…,k̂,…,n],p,q)`, with one more minus sign than the product law
(7.2.4), equals `(−1)^{k+gr(p)}` times the boundary orientation `y` of the ambient stratum,
`-x = (−1)^{k+g} • y`. -/
def faceOrientation {A : Type} [AddCommGroup A] (k : ℕ) (g : ℤ) (x y : A) : Prop :=
  -x = flowSign k g • y

end ImplicitAtlas.Full.FA
end
