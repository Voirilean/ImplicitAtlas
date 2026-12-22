import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (i)–(ii) (pp. 62–63): the first two pieces of data of an `n`-simplex of the
resolution `Z̃• → Z•`, namely a map `f : Δⁿ → Z•` and an `H`-invariant subatlas `B ⊆ f*A` with
each `B̄(σ,p,q)` finite.  Card FA06-A2a (SPEC): definitions only.

The structure carries the pulled-back triple `(f*X, f*A, f*ω)` over `Δⁿ` as data.  Only the
underlying F-module of `f*X` is pinned to the canonical pullback (`pullback_fmodule`); the
comparison of strata, atlases and orientations with `A` and `ω` (Rem. 7.5.4) is not part of this
structure.  Items (iii)–(vi) of Definition 7.5.3 are added by the next card.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]

/-- Definition 7.5.3 (i)–(ii): the map `f : Δⁿ → Z•`, a pulled-back triple `(f*X, f*A, f*ω)` over
`Δⁿ`, and an `H`-invariant subatlas `B ⊆ f*A` with each `B̄(σ,p,q)` finite. -/
structure ResolutionAtlasData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) where
  /-- (i) the map `f : Δⁿ → Z•`. -/
  toSemiMap : SemiMap (SemiBase.stdSimplex n) Z
  /-- `f*X`: an `H`-equivariant flow category diagram over `Δⁿ`. -/
  pullbackDiagram : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex n)
    (Generators.pullback toSemiMap.toHom P) H
  /-- `f*A`: an `H`-equivariant implicit atlas on `f*X`. -/
  pullbackAtlas : EquivariantCornerAtlas pullbackDiagram
  /-- `f*ω`: `H`-equivariant coherent orientations for `f*A`. -/
  pullbackOrientation : CornerAtlas.EquivariantCoherentOrientation pullbackDiagram pullbackAtlas
  /-- The underlying F-module of `f*X` is the pullback of that of `X`. -/
  pullback_fmodule : pullbackDiagram.toFlowCategoryDiagram.X =
    E.toFlowCategoryDiagram.X.pullback toSemiMap.toHom
  /-- (ii) the index sets `B̄(σ,p,q) ⊆ Ā(f(σ),p,q)`. -/
  B : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), Set (pullbackAtlas.index t)
  /-- (ii) each `B̄(σ,p,q)` is finite. -/
  B_finite : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), (B t).Finite
  /-- (ii) `B` is `H`-invariant. -/
  B_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    pullbackAtlas.barAct g t '' B t = B (pullbackDiagram.gen.triple g t)

end ImplicitAtlas.Full.FA
end
