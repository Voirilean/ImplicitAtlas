import ImplicitAtlas.Specs.Full.FA.ResolutionFundamentalData

/-!
# Resolution data of Definition 7.5.3 (i)–(vi)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (pp. 62–63) and Convention 7.0.1 (ground commutative ring `R`).

This module is the confluence point of cards FA06-A2b1 and FA06-A2b2: `ResolutionData` is the
single name under which downstream cards import the complete resolution data of an `n`-simplex of
the resolution over an arbitrary commutative ring `R`.  It is an abbreviation for
`ResolutionFundamentalData`, whose `extends` chain is

* `ResolutionAtlasData` (card FA06-A2a): items (i)–(ii), the atlas `(f*X, f*A, f*ω, B)`;
* `ResolutionChainData` (card FA06-A2b1): items (iii)–(iv), the finite subatlas `subAtlasB`,
  its §7.3 augmentation data over `R`, the fundamental cycles `[E_α]`, and the system of chains
  `λ` on `C_•vir(f*X rel ∂;B)⁺` pinned to `AugmentedFlow.augRel`/`augBd`/`augArrow`;
* `ResolutionFundamentalData` (card FA06-A2b2): items (v)–(vi), the obstruction complex
  `C_•(E;B)⁺` pinned to `AugmentedFlow.augObs`, its cofibrant replacement `Q`, the map `s_*`
  pinned to `AugmentedFlow.sStar`, the lifted chain `λ̃`, the fundamental cycle `[E]` pinned to
  `topVectorCycle`, and the fundamental class map `[[E]] : Q → R`.

`resolutionBoundaryLifting` (the statement of Proposition 7.5.5) is re-exported by the same
import.  Definitions only, no proofs.
-/

namespace ImplicitAtlas.Full.FA

/-- Definition 7.5.3 (i)–(vi) over a commutative ring `R`: the complete resolution data
`((f*X, f*A, f*ω, B), ([E_α]), ((μ,λ)), ((Q,π),λ̃,[[E]]))` attached to an `n`-simplex of the
resolution.  Abbreviation for `ResolutionFundamentalData`, so that
`import ImplicitAtlas.Specs.Full.FA.ResolutionData` provides items (i)–(vi) and
`resolutionBoundaryLifting` at once. -/
abbrev ResolutionData {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R] (n : ℕ) :=
  ResolutionFundamentalData E A ω n R

end ImplicitAtlas.Full.FA
