import ImplicitAtlas.Specs.Full.FA.PullbackIdentification
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Main

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (i)–(ii) (pp. 62–63): the first two pieces of data of an `n`-simplex of the
resolution `Z̃• → Z•`, namely a map `f : Δⁿ → Z•` and an `H`-invariant subatlas `B ⊆ f*A` with
each `B̄(σ,p,q)` finite.  Card FA06-A2a (SPEC).

The pulled-back triple `(f*X, f*A, f*ω)` is not data: as in the paper it is the pullback
(Def. 7.2.4, 7.2.6, Rem. 7.5.4), here `ResolutionPullback.diagram / atlas / orientation`.
Its identification with `(X, A, ω)` at `(fσ,p,q)` is `pullback_pinned`.  Items (iii)–(vi) of
Definition 7.5.3 are added by the next card.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- Definition 7.5.3 (i)–(ii): the map `f : Δⁿ → Z•` and an `H`-invariant subatlas `B ⊆ f*A`
with each `B̄(σ,p,q)` finite. -/
structure ResolutionAtlasData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) where
  /-- (i) the map `f : Δⁿ → Z•`. -/
  toSemiMap : SemiMap (SemiBase.stdSimplex n) Z
  /-- (ii) the index sets `B̄(σ,p,q) ⊆ Ā(f(σ),p,q)`. -/
  B : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    Set ((ResolutionPullback.atlas A toSemiMap.toHom).index t)
  /-- (ii) each `B̄(σ,p,q)` is finite. -/
  B_finite : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P), (B t).Finite
  /-- (ii) `B` is `H`-invariant. -/
  B_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    (ResolutionPullback.atlas A toSemiMap.toHom).barAct g t '' B t =
      B ((ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)

namespace ResolutionAtlasData

variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ}
  (ρ : ResolutionAtlasData E A ω n)

/-- `f*X`. -/
abbrev pullbackDiagram : EquivariantFlowCategoryDiagram (SemiBase.stdSimplex n)
    (Generators.pullback ρ.toSemiMap.toHom P) H :=
  ResolutionPullback.diagram E ρ.toSemiMap.toHom

/-- `f*A`. -/
abbrev pullbackAtlas : EquivariantCornerAtlas ρ.pullbackDiagram :=
  ResolutionPullback.atlas A ρ.toSemiMap.toHom

/-- `f*ω`. -/
abbrev pullbackOrientation :
    CornerAtlas.EquivariantCoherentOrientation ρ.pullbackDiagram ρ.pullbackAtlas :=
  ResolutionPullback.orientation ω ρ.toSemiMap.toHom

/-- The underlying F-module of `f*X` is the pullback of that of `X`. -/
theorem pullback_fmodule : ρ.pullbackDiagram.toFlowCategoryDiagram.X =
    E.toFlowCategoryDiagram.X.pullback ρ.toSemiMap.toHom := rfl

/-- Rem. 7.5.4: `(f*X, f*A, f*ω)` is identified with the pullback of `(X, A, ω)`. -/
theorem pullback_pinned : Nonempty (PullbackIdentification A ω ρ.toSemiMap.toHom
    ρ.pullbackAtlas ρ.pullbackOrientation) :=
  ((ResolutionPullback.orientation_proved E A ω).1 ρ.toSemiMap.toHom).2

end ResolutionAtlasData

end ImplicitAtlas.Full.FA
end
