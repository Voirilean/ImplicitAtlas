import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- Def. 7.7.3 (p. 69): the coefficient of (7.7.3) is the value of the `H`-invariant map `[[E]]`
(Def. 7.5.1 (vi)) on the fundamental chain `λ̃` (Def. 7.5.1 (v)) of a simplex of the resolution.
`λ̃` has degree `vdim`, while `R` is concentrated in degree `0`: the coefficient is `[[E]](λ̃)` in
virtual dimension `0` and `0` otherwise. -/
example {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R] (n : ℕ)
    (ρ : ResolutionData E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    twistedCoefficient ρ t =
      if h : t.vdim = 0 then
        ((ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom
          (((ρ.replacement.Q.obj t).XIsoOfEq
            (show FreeResolution.cochainDegree t = 0 by
              unfold FreeResolution.cochainDegree; omega)).hom.hom (ρ.lamTilde t))))
      else 0 := rfl

/-- Def. 7.7.6 (i)–(ii) (p. 72): the flow spaces `X(σᵢ, p, q)` of a degenerate system over a
vertex `v` (`FModule.space`, `Empty` for inadmissible triples). -/
example {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) {v : Z.cell 0} (d : ∀ i : ℕ, Z.cell i)
    (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v) (i : ℕ) (p q : P.gen v) :
    degenerateFlowSpace E d hv hv' i p q =
      FModule.space E.toFlowCategoryDiagram.X (d i) (cast (congrArg P.gen (hv i).symm) p)
        (cast (congrArg P.gen (hv' i).symm) q) := rfl

end ImplicitAtlas.Full.FA
