import ImplicitAtlas.Specs.Full.FA.ResolutionFundamentalData

/-!
# Resolution data of Definition 7.5.3 (i)–(vi)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (pp. 62–63).

This module is the confluence point of cards FA06-A2b1 and FA06-A2b2: `ResolutionData` is the
single name under which downstream cards import the complete resolution data of an `n`-simplex of
the resolution.  It is an abbreviation for `ResolutionFundamentalData`, whose `extends` chain is

* `ResolutionAtlasData` (card FA06-A2a): items (i)–(ii), the atlas `(f*X, f*A, f*ω, B)`;
* `ResolutionChainData` (card FA06-A2b1): items (iii)–(iv), the fundamental cycles `[E_α]` and
  the system of chains `λ` on `C_•vir(f*X rel ∂;B)⁺` with the boundary data `(μ,λ)`;
* `ResolutionFundamentalData` (card FA06-A2b2): items (v)–(vi), the obstruction complex
  `C_•(E;B)⁺`, its cofibrant replacement `Q`, the lifted chain `λ̃` and the fundamental class
  map `[[E]] : Q → ℤ`.

`resolutionBoundaryLifting` (the statement of Proposition 7.5.5) is re-exported by the same
import.  Definitions only, no proofs; the degree bookkeeping is recorded in `notes/FA06-A2b.tex`
and in the notes of the sub-cards.
-/

namespace ImplicitAtlas.Full.FA

/-- Definition 7.5.3 (i)–(vi): the complete resolution data
`((f*X, f*A, f*ω, B), ([E_α]), ((μ,λ)), ((Q,π),λ̃,[[E]]))` attached to an `n`-simplex of the
resolution.  Abbreviation for `ResolutionFundamentalData`, so that
`import ImplicitAtlas.Specs.Full.FA.ResolutionData` provides items (i)–(vi) and
`resolutionBoundaryLifting` at once. -/
abbrev ResolutionData {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) :=
  ResolutionFundamentalData E A ω n

end ImplicitAtlas.Full.FA
