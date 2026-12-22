import ImplicitAtlas.Specs.Full.FA.ResolutionAtlasData
import ImplicitAtlas.Specs.Full.FA.FreeResolutionModule
import ImplicitAtlas.Specs.Full.FA.AugmentedFlow

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
Definition 7.5.3 (iii)–(iv) (pp. 62–63): the fundamental cycles `[E_α]` and the system of chains
`λ`, written in the F-module language of Remark 7.5.2.  Card FA06-A2b1 (SPEC): definitions only.

The complexes `C_•vir(f*X rel ∂;B)⁺` and `C_•vir(∂f*X;B)⁺`, the arrow between them, the action of
`H` on the former and the identification of the homology of the mapping cone with the global
sections of the orientation sheaf are data of this structure; they are not pinned to the
constructions of §7.3, which require a finite index set for the whole atlas.  The sections
`f*ω` are those of `pullbackOrientation`.  Items (v)–(vi) are added by the next card.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory
open scoped Classical

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]

namespace Resolution

/-- One covering group, obstruction space and representation, as a system of labels over a point. -/
def unitLabels (l : IndexLabel) : GA.Labels.{0, 0} Unit where
  Γ _ := l.Γ
  group _ := l.group
  finiteGroup _ := l.finiteGroup
  E _ := l.E
  normed _ := l.normed
  normedSpace _ := l.normedSpace
  finiteDimensional _ := l.finiteDimensional
  ρ _ := l.ρ

/-- The action of `H` on `B̄ = ∐ B̄(σ,p,q)` for an `H`-invariant subatlas `B`. -/
def actB {Y : SemiBase} {Q : Generators Y} {D : EquivariantFlowCategoryDiagram Y Q H}
    (Atl : EquivariantCornerAtlas D) (B : ∀ t : FlowTriple Q, Set (Atl.index t))
    (hB : ∀ (g : H) (t : FlowTriple Q), Atl.barAct g t '' B t = B (D.gen.triple g t))
    (g : H) (α : Σ t : FlowTriple Q, ↥(B t)) : Σ t : FlowTriple Q, ↥(B t) :=
  ⟨D.gen.triple g α.1, Atl.barAct g α.1 α.2.1, by
    rw [← hB g α.1]
    exact Set.mem_image_of_mem _ α.2.2⟩

end Resolution

/-- Definition 7.5.3 (i)–(iv): an `n`-simplex `f` of the resolution with `(f*X, f*A, f*ω, B)`,
the fundamental cycles `[E_α]` and the system of chains `λ`. -/
structure ResolutionChainData (E : EquivariantFlowCategoryDiagram Z P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ)
    extends ResolutionAtlasData E A ω n where
  /-- The covering group, obstruction space and representation `(Γ_α, E_α, ρ_α)` of `α ∈ B̄`. -/
  obsLabel : (Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)) → IndexLabel
  /-- At every corner at which `α` occurs, the atlas `f*A` carries the label of `α`. -/
  obsLabel_spec : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (s : pullbackDiagram.toFlowCategoryDiagram.X.Strata t)
    (c : cornerIndex pullbackDiagram.toFlowCategoryDiagram pullbackAtlas.index t s)
    (hc : c.2 ∈ B c.1.1.triple),
    labelAt (pullbackAtlas.atlas t s).atlas.lab c = obsLabel ⟨c.1.1.triple, c.2, hc⟩
  /-- The obstruction data is `H`-invariant. -/
  obsLabel_act : ∀ (g : H)
    (α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)),
    obsLabel (Resolution.actB pullbackAtlas B B_invariant g α) = obsLabel α
  /-- (iii) one fundamental cycle `[E_α] ∈ C_•(E;α)` for every `α ∈ B̄`. -/
  cycle : ∀ α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t),
    AugmentedFlow.VectorCycle ℤ (Resolution.unitLabels (obsLabel α)) Finset.univ
  /-- (iii) the collection of cycles is `H`-invariant. -/
  cycle_invariant : ∀ (g : H)
    (α : Σ t : FlowTriple (Generators.pullback toSemiMap.toHom P), ↥(B t)),
    HEq (cycle (Resolution.actB pullbackAtlas B B_invariant g α)).val (cycle α).val
  /-- (iv) `C_•vir(f*X rel ∂;B)⁺`, as an F-module of complexes. -/
  relFModule : FModule (SuperComplex ℤ) (Generators.pullback toSemiMap.toHom P)
  /-- (iv) the chains are supported inside `supp f*X`. -/
  relSupp : ∀ t, relFModule.Supp t → pullbackDiagram.toFlowCategoryDiagram.X.Supp t
  /-- The free F-module `ℤ[S_W]` of Remark 7.5.2 for `W = C_•vir(f*X rel ∂;B)⁺`. -/
  resolution : FreeResolutionModule ℤ relFModule FreeResolution.cochainDegree
  /-- (iv) the system of chains `λ`, as a map of F-modules `ℤ[S_W] → W` (Remark 7.5.2). -/
  chainMap : resolution.toFModule ⟶ relFModule
  /-- The action of `H` on `C_•vir(f*X rel ∂;B)⁺`. -/
  relAct : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    relFModule.obj t ⟶ relFModule.obj (pullbackDiagram.gen.triple g t)
  /-- The identity of `H` acts trivially. -/
  relAct_one : ∀ t, HEq (relAct 1 t) (𝟙 (relFModule.obj t))
  /-- The action is compatible with multiplication in `H`. -/
  relAct_mul : ∀ (g h : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (relAct (g * h) t) (relAct h t ≫ relAct g (pullbackDiagram.gen.triple h t))
  /-- (iv) the system of chains `λ` is `H`-invariant. -/
  chain_invariant : ∀ (g : H) (t : FlowTriple (Generators.pullback toSemiMap.toHom P)),
    HEq (((relAct g t).f (FreeResolution.cochainDegree t)).hom
        (resolution.chainOfFModuleHom chainMap t))
      (resolution.chainOfFModuleHom chainMap (pullbackDiagram.gen.triple g t))
  /-- `C_•vir(∂f*X;B)⁺`. -/
  bdFModule : FModule (SuperComplex ℤ) (Generators.pullback toSemiMap.toHom P)
  /-- The natural map `C_•vir(∂f*X;B)⁺ → C_•vir(f*X rel ∂;B)⁺`. -/
  bdArrow : bdFModule ⟶ relFModule
  /-- The boundary chains `μ`. -/
  mu : ∀ t, (bdFModule.obj t).X (FreeResolution.cochainDegree t + 1)
  /-- `μ` is a cycle. -/
  mu_closed : ∀ t, ((bdFModule.obj t).d (FreeResolution.cochainDegree t + 1)
    (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0
  /-- `dλ = μ`. -/
  d_chain : ∀ t, ((relFModule.obj t).d (FreeResolution.cochainDegree t)
      (FreeResolution.cochainDegree t + 1)).hom (resolution.chainOfFModuleHom chainMap t) =
    ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)
  /-- The identification of the homology of the mapping cone of `bdArrow`, in the degree of `λ`,
  with the global sections `Ȟ⁰(f*X; o)` of the orientation sheaf. -/
  coneIso : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
    (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
      (HA.sheafifyOpen (pullbackOrientation.O t
        (FModule.Strata.top pullbackDiagram.toFlowCategoryDiagram.X t h)).openModule).obj ⊤
  /-- (iv) `(μ,λ)` is a cycle of the mapping cone whose class is `f*ω`.  With the sign
  convention of `CochainComplex.mappingCone` the cycle is `(-μ, λ)`. -/
  pair_class : ∀ (t : FlowTriple (Generators.pullback toSemiMap.toHom P))
    (h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
    ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
      ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
          (FreeResolution.cochainDegree t)).hom z =
        ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
            (FreeResolution.cochainDegree t) (by omega)).hom (-(mu t)) +
          ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
            (FreeResolution.cochainDegree t)).hom (resolution.chainOfFModuleHom chainMap t) ∧
      (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
          (FreeResolution.cochainDegree t)).hom z) =
        GA.sectionToSheafification (pullbackOrientation.O t
            (FModule.Strata.top pullbackDiagram.toFlowCategoryDiagram.X t h)) ⊤
          (fun x => pullbackOrientation.ω t h x.val) (pullbackOrientation.ω_section t h)

end ImplicitAtlas.Full.FA
end
