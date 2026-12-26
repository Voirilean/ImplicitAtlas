import Mathlib
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-!
# Resolution data: the obstruction complex, its cofibrant replacement and the fundamental class

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (v)–(vi) (pp. 62–63), Convention 7.0.1 (ground commutative ring `R`), and the
statement of Proposition 7.5.5 (p. 64).

This structure extends `ResolutionChainData` (items (i)–(iv)) over an arbitrary commutative ring
`R` (`[CommRing R]`) by the two remaining items of Definition 7.5.3, pinned to the §7.3
constructions of `AugmentedFlow`:

* (v) the `F`-module complex `C_•(E;B)⁺` of chains on the obstruction spaces (`obstruction`),
  pinned via `obsIso` to `AugmentedFlow.augObs`, its cofibrant replacement `Q := QC_•(E;B)⁺`
  (`replacement.Q`, with the surjective quasi-isomorphism `π : Q → C_•(E;B)⁺`), the map `s_*`
  of (7.3.10) as a map of `F`-modules (`sStarData`), pinned via `sStarData_eq` to
  `AugmentedFlow.sStar`, and the `H`-invariant system of chains `λ̃` on `Q` lifting `s_*λ`
  (`lamSystem`, with accessor `lamTilde`);
* (vi) the constant `F`-module `R` (concentrated in degree zero, products are multiplication and
  faces are identities), the fundamental cycle `[E]` pinned via `fundamentalCycle_eq` to the
  `s_top` vertex inclusion of `topVectorCycle : AugmentedFlow.VectorCycle R ...`, and the
  `H`-invariant map of `F`-modules `[[E]] : Q → R` sending the fundamental class to `1`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

open CategoryTheory MonoidalCategory

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- Definition 7.5.3 (v)–(vi) over a commutative ring `R`: the data `((Q, π), λ̃, [[E]])` attached
to an `n`-simplex of the resolution, on top of the data `(i)`–(iv) of `ResolutionChainData`, with
`obstruction`, `sStarData`, and `fundamentalCycle` pinned to §7.3 (`AugmentedFlow`). -/
structure ResolutionFundamentalData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (n : ℕ) (R : Type := ℤ) [CommRing R]
    extends ResolutionChainData E A ω n R where
  /-- (v) The `F`-module complex `C_•(E;B)⁺` of chains on the obstruction spaces (Def 7.3.3),
  normalised so that the fundamental cycles lie in cochain degree `0`. -/
  obstruction : FModule (SuperComplex R) (Generators.pullback toSemiMap.toHom P)
  /-- Pinning `obstruction.obj t` to §7.3 `AugmentedFlow.augObs`. -/
  obsIso :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
      obstruction.obj t ≅ Resolution.augObsB (augObsCoh t)
  /-- The product and face maps of `C_•(E;B)⁺` are those of Definition 7.3.3. -/
  obstructionPinned :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ResolutionPinning.ObstructionPinned augData augCoh augObsCoh augPushCoh obstruction obsIso
      faceData prodData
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
  /-- (7.3.10): `s_* : C^{vdim + •}_vir(f*X rel ∂;B)⁺ → C_{-•}(E;B)⁺`, the map of `F`-modules
  from the (shifted) relative virtual complex to the obstruction complex. -/
  sStarData : FModule.Hom relFModule obstruction
  /-- Pinning `sStarData` to §7.3 `AugmentedFlow.sStar` via `relIso` and `obsIso`. -/
  sStarData_eq :
    ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
      sStarData.app t ≫ (obsIso t).hom =
        (relIso t).hom ≫ Resolution.sStarB (augPushCoh t) (augCoh t) (augObsCoh t)
  /-- (v) The system of chains `λ̃` on `Q` (Definition 7.5.1), of cochain degree
  `cochainDegree t = -vdim t`: `dλ̃` is given by the products and faces of `λ̃`. -/
  lamSystem : Resolution.ChainSystemData replacement.Q FreeResolution.cochainDegree
  /-- (v) The image of `λ̃` in `C_•(E;B)⁺` is `s_*λ`. -/
  pi_lamTilde : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    ((replacement.π.app t).f (FreeResolution.cochainDegree t)).hom (lamSystem.chain t) =
      ((sStarData.app t).f (FreeResolution.cochainDegree t)).hom (chainSystem.chain t)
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
    HEq (((replacementAct g t).f (FreeResolution.cochainDegree t)).hom (lamSystem.chain t))
      (lamSystem.chain (pullbackDiagram.gen.triple g t))
  /-- (vi) The `F`-module which for every `(σ,p,q)` is `R` concentrated in degree zero. -/
  const : FModule (SuperComplex R) (Generators.pullback toSemiMap.toHom P)
  /-- (vi) Identification of the degree-zero part of `const` with `R`. -/
  constIso : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    R ≃ₗ[R] (const.obj t).X 0
  /-- (vi) `const` is concentrated in degree zero (zero `R`-module in non-zero degrees). -/
  const_vanish : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (i : ℤ), i ≠ 0 →
    Subsingleton ↥((const.obj t).X i)
  /-- (vi) The product maps of `R` are multiplication (degree convention of `FA06-A1 Homogeneous`). -/
  const_prod : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback toSemiMap.toHom P).gen (SemiBase.vertexAt _ t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback toSemiMap.toHom P).action _ t.p <
      (Generators.pullback toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback toSemiMap.toHom P).action _ q <
      (Generators.pullback toSemiMap.toHom P).action _ t.q) (a b : R),
    ((const.prod t k q hl hr).f 0).hom
        (FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
          ((constIso (t.right k q hr)) b)) =
      (constIso t) (a * b)
  /-- (vi) The face maps of `R` are identities. -/
  const_face : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
    ((const.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a
  /-- The top-stratum fundamental cycle `[E_{B(σ,p,q)}] ∈ C_0(E; B_{≥ s_top})` (a `VectorCycle`
  representing the fundamental class `IsVectorFundamental` of the obstruction space). -/
  topVectorCycle :
    letI : ∀ t, Finite (subAtlasB.index t) := Resolution.subAtlasBFinite B_finite subAtlasB_index
    ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
      (h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
      AugmentedFlow.VectorCycle R
        (subAtlasB.atlas t (FModule.Strata.top pullbackDiagram.toFlowCategoryDiagram.X t h)).atlas.lab
        Finset.univ
  /-- The fundamental cycle `[E] ∈ C_0(E;B)⁺` ((4.2.3): the canonical generator of the homology
  of `C_•(E;I)`), as a cycle of degree `0`. -/
  fundamentalCycle : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    (obstruction.obj t).X 0
  fundamentalCycle_closed : ∀ t : FlowTriple (Generators.pullback toSemiMap.toHom P),
    ((obstruction.obj t).d 0 1).hom (fundamentalCycle t) = 0
  /-- Pinning `fundamentalCycle` on the support to the `s_top` vertex inclusion of `topVectorCycle`
  in `AugmentedFlow.augObs`. -/
  fundamentalCycle_eq :
    ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
      (h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
      ((obsIso t).hom.f 0).hom (fundamentalCycle t) =
        ((HA.vertexIncl (Resolution.obsDiagB (augObsCoh t))
          (FModule.Strata.top pullbackDiagram.toFlowCategoryDiagram.X t h)).f 0).hom
          (topVectorCycle t h).val
  /-- (vi) The map of `F`-modules `[[E]] : QC_•(E;B)⁺_R → R`. -/
  fundamentalMap : FModule.Hom replacement.Q const
  /-- (vi) `[[E]]` sends the fundamental class to `1`: on the support of `f*X`, every closed lift
  `w ∈ Q_0` of the fundamental cycle is sent to `1`.
  The support hypothesis is needed because `C_•(E;B)⁺` is supported inside `supp X`
  (Def 7.3.3 and the remark after it), so `[[E]]` cannot send anything to `1` outside it.
  The hypothesis `dw = 0` is needed because `[E]` is a homology class: `π` is surjective but has a
  nonzero kernel in degree `0`, on which `[[E]]` is not determined. -/
  fundamental_to_one : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (_ : pullbackDiagram.toFlowCategoryDiagram.X.Supp t)
    (w : ↥((replacement.Q.obj t).X 0)),
    ((replacement.Q.obj t).d 0 1).hom w = 0 →
    ((replacement.π.app t).f 0).hom w = fundamentalCycle t →
      ((fundamentalMap.app t).f 0).hom w = (constIso t) 1
  /-- (vi) `[[E]]` is `H`-invariant (`R` carries the trivial action). -/
  fundamental_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (w : ↥((replacement.Q.obj t).X 0)),
    ((constIso (pullbackDiagram.gen.triple g t)).symm)
        (((fundamentalMap.app (pullbackDiagram.gen.triple g t)).f 0).hom
          (((replacementAct g t).f 0).hom w)) =
      ((constIso t).symm) (((fundamentalMap.app t).f 0).hom w)

/-- (v) The chain `λ̃_{σ,p,q} ∈ QC_•(E;B)⁺(σ,p,q)`, of cochain degree `cochainDegree = -vdim`. -/
def ResolutionFundamentalData.lamTilde {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type}
    [Group H] {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionFundamentalData E A ω n R)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (ρ.replacement.Q.obj t).X (FreeResolution.cochainDegree t) :=
  ρ.lamSystem.chain t

/-- Proposition 7.5.5 (statement): the resolution data of Definition 7.5.3 gives the boundary
lifting property for the semi-map underlying the resolution. -/
def resolutionBoundaryLifting {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionFundamentalData E A ω n R) : Prop :=
  boundaryLifting ρ.toResolutionChainData.toResolutionAtlasData.toSemiMap

end ImplicitAtlas.Full.FA
