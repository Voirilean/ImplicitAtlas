import Mathlib
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-!
# Resolution data: the obstruction complex, its cofibrant replacement and the fundamental class

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (v)–(vi) (pp. 62–63), and the statement of Proposition 7.5.5 (p. 64).

This structure extends `ResolutionChainData` (items (i)–(iv), card FA06-A2b1) by the two
remaining items of Definition 7.5.3:

* (v) the `F`-module complex `C_•(E;B)⁺` of chains on the obstruction spaces (here `obstruction`),
  its cofibrant replacement `Q := QC_•(E;B)⁺` (here `replacement.Q`, with the surjective
  quasi-isomorphism `π : Q → C_•(E;B)⁺`), the map `s_*` of (7.3.10), and the `H`-invariant
  chain `λ̃` on `Q` lifting `s_*λ`;
* (vi) the constant `F`-module `ℤ` (concentrated in degree zero, products are multiplication and
  faces are identities) and the `H`-invariant map of `F`-modules `[[E]] : Q → ℤ` sending the
  fundamental class to `1`.

Proposition 7.5.5 states that this data makes `Z̃_• → Z_•` a trivial Kan fibration; the
boundary-lifting property it implies is `resolutionBoundaryLifting`, which by definition is the
`boundaryLifting` condition of `BoundaryLifting.lean` for the semi-map induced by the underlying
`ResolutionAtlasData`.  Card FA06-A2b2 (SPEC): definitions only, no proofs.

Degrees.  The paper normalises the complexes `C_•(E;I)` so that the fundamental cycle `[E_I]`
lies in degree zero ((4.2.3): `C_•(E;I) = C_{dim E_I + •}(E_I, E_I ∖ 0; o∨_{E_I})`, whose
homology is `R` concentrated in degree zero).  Accordingly `λ̃` and the fundamental class are
recorded in cochain degree `0`, and `s_*` is recorded as the map of degree `cochainDegree t`
(the mainline convention `s_* : C^{vdim + •}_vir → C_{-•}(E;A)⁺`, see
`AugmentedFlow/Obstruction.lean`), i.e. a chain map from the shifted relative complex to the
obstruction complex.  In this normalisation the identity `dλ̃ = μ̃` of (7.5.1) is not homogeneous
with respect to the chain maps `prod`/`face` of the mainline `FModule` formalism, so it is not
recorded here; the items used downstream are the lift property `π(λ̃) = s_*λ`, the support
condition and the `H`-invariance, exactly as listed in Definition 7.5.3 (v).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

open CategoryTheory MonoidalCategory

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]

/-- Definition 7.5.3 (v)–(vi): the data `((Q, π), λ̃, [[E]])` attached to an `n`-simplex of the
resolution, on top of the data `(i)`–(iv) of `ResolutionChainData`. -/
structure ResolutionFundamentalData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ)
    extends ResolutionChainData E A ω n where
  /-- (v) The `F`-module complex `C_•(E;B)⁺` of chains on the obstruction spaces (Def 7.3.3),
  normalised so that the fundamental cycles lie in cochain degree `0`. -/
  obstruction : FModule (SuperComplex ℤ) (Generators.pullback toSemiMap.toHom P)
  /-- The support of `C_•(E;B)⁺` is contained in the support of `X` (text after (7.3.9)), so
  `λ̃` is supported inside `supp X`. -/
  obstruction_supp : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    obstruction.Supp t → pullbackDiagram.toFlowCategoryDiagram.X.Supp t
  /-- Def 7.4.5: the strata of `C_•(E;B)⁺` are finite, so its cofibrant replacement exists. -/
  obstruction_strata : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    Finite (FModule.Strata obstruction t)
  /-- (v) The cofibrant replacement `Q := QC_•(E;B)⁺` with the surjective quasi-isomorphism
  `π : Q → C_•(E;B)⁺` (Def 7.4.5); `replacement.supp` identifies the support of `Q` with that
  of `C_•(E;B)⁺`. -/
  replacement : obstruction.CofibrantReplacement
  /-- (7.3.10): `s_* : C^{vdim + •}_vir(f*X rel ∂;B)⁺ → C_{-•}(E;B)⁺`, as a map of complexes of
  degree `cochainDegree t = -vdim t`, i.e. a chain map from the shifted relative complex. -/
  sStarData : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (i : ℤ),
    (relFModule.obj t).X (i + FreeResolution.cochainDegree t) ⟶ (obstruction.obj t).X i
  sStarData_chain : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (i : ℤ),
    (relFModule.obj t).d (i + FreeResolution.cochainDegree t) (i + 1 + FreeResolution.cochainDegree t)
      ≫ sStarData t (i + 1) = sStarData t i ≫ (obstruction.obj t).d i (i + 1)
  /-- (v) The `H`-invariant chain `λ̃` on `Q`, in cochain degree `0`. -/
  lamTilde : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    (replacement.Q.obj t).X 0
  /-- (v) The image of `λ̃` in `C_•(E;B)⁺` is `s_*λ`. -/
  pi_lamTilde : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    ((replacement.π.app t).f 0).hom (lamTilde t) = (sStarData t 0).hom
      (cast (congrArg (fun i => ↥((relFModule.obj t).X i)) (Int.zero_add (FreeResolution.cochainDegree t))).symm
        (resolution.chainOfFModuleHom chainMap t))
  /-- The action of `H` on `Q := QC_•(E;B)⁺`. -/
  replacementAct : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    replacement.Q.obj t ⟶ replacement.Q.obj (pullbackDiagram.gen.triple g t)
  replacementAct_one : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    HEq (replacementAct 1 t) (𝟙 (replacement.Q.obj t))
  replacementAct_mul : ∀ (g h : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (replacementAct (g * h) t)
      (replacementAct h t ≫ replacementAct g (pullbackDiagram.gen.triple h t))
  /-- (v) `λ̃` is `H`-invariant. -/
  lamTilde_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (((replacementAct g t).f 0).hom (lamTilde t))
      (lamTilde (pullbackDiagram.gen.triple g t))
  /-- (vi) The `F`-module which for every `(σ,p,q)` is `ℤ` concentrated in degree zero. -/
  const : FModule (SuperComplex ℤ) (Generators.pullback toSemiMap.toHom P)
  /-- (vi) Identification of the degree-zero part of `const` with `ℤ`. -/
  constIso : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    ℤ ≃ₗ[ℤ] (const.obj t).X 0
  /-- (vi) `const` is concentrated in degree zero (zero `ℤ`-module in non-zero degrees). -/
  const_vanish : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (i : ℤ), i ≠ 0 →
    Subsingleton ↥((const.obj t).X i)
  /-- (vi) The product maps of `ℤ` are multiplication (degree convention of `FA06-A1 Homogeneous`). -/
  const_prod : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback toSemiMap.toHom P).gen (SemiBase.vertexAt _ t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback toSemiMap.toHom P).action _ t.p <
      (Generators.pullback toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback toSemiMap.toHom P).action _ q <
      (Generators.pullback toSemiMap.toHom P).action _ t.q) (a b : ℤ),
    ((const.prod t k q hl hr).f 0).hom
        (FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
          ((constIso (t.right k q hr)) b)) =
      (constIso t) (a * b)
  /-- (vi) The face maps of `ℤ` are identities. -/
  const_face : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) (a : ℤ),
    ((const.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a
  /-- The fundamental cycle `[E] ∈ C_0(E;B)⁺` ((4.2.3): the canonical generator of the homology
  of `C_•(E;I)`), as a cycle of degree `0`. -/
  fundamentalCycle : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    (obstruction.obj t).X 0
  fundamentalCycle_closed : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    ((obstruction.obj t).d 0 1).hom (fundamentalCycle t) = 0
  /-- (vi) The map of `F`-modules `[[E]] : QC_•(E;B)⁺_ℤ → ℤ`. -/
  fundamentalMap : FModule.Hom replacement.Q const
  /-- (vi) `[[E]]` sends the fundamental class to `1`: every lift `w ∈ Q_0` of the fundamental
  cycle is sent to `1`. -/
  fundamental_to_one : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (w : ↥((replacement.Q.obj t).X 0)),
    ((replacement.π.app t).f 0).hom w = fundamentalCycle t →
      ((fundamentalMap.app t).f 0).hom w = (constIso t) 1
  /-- (vi) `[[E]]` is `H`-invariant (`ℤ` carries the trivial action). -/
  fundamental_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (w : ↥((replacement.Q.obj t).X 0)),
    ((constIso (pullbackDiagram.gen.triple g t)).symm)
        (((fundamentalMap.app (pullbackDiagram.gen.triple g t)).f 0).hom
          (((replacementAct g t).f 0).hom w)) =
      ((constIso t).symm) (((fundamentalMap.app t).f 0).hom w)

/-- Proposition 7.5.5 (statement): the resolution data of Definition 7.5.3 gives the boundary
lifting property for the semi-map underlying the resolution. -/
def resolutionBoundaryLifting {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ}
    (ρ : ResolutionFundamentalData E A ω n) : Prop :=
  boundaryLifting ρ.toResolutionChainData.toResolutionAtlasData.toSemiMap

end ImplicitAtlas.Full.FA
