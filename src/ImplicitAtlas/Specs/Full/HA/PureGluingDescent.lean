import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction

/-!
# Pardon, Lemma A.8.2: gluing covers, gluing pieces and the pure gluing statement

This file fixes the vocabulary of Lemma A.8.2 of Pardon (arXiv:1309.2370, pp. 129–130).

* A *gluing cover* is a finite family of open sets `U : Finset ι → Set X` covering `X` which
  satisfies the two compatibility axioms (i) `U_I ∩ U_K ⊆ U_J` for `I ⊆ J ⊆ K` and
  (ii) `U_I ∩ U_J ⊆ U_{I ∪ J}` (`gluingCover`).
* The *gluing pieces* `G_{IJ}` are the (pre)sheaves of sections of `G` supported in `U_I ∩ U_J`
  (`gluingPiece`); for a sheaf `G` this is the extension by zero `j_{IJ,!} j_{IJ}^* G` of A.3.5(ii)
  for the open embedding `j_{IJ} : U_I ∩ U_J ↪ X` (`gluingInclusion`).  Here they are modelled as
  the sub-(pre)sheaf of sections vanishing on a neighbourhood of the complement, which is defined
  for arbitrary presheaves and comes with canonical structure maps `G_{IJ} → G_{I'J'}`
  (`gluingPieceMap`, for `I ⊆ I' ⊆ J' ⊆ J`, by axiom (i)) and a canonical counit `G_{II} → G`
  (`gluingCounit`).
* `GluingIsos G U hU F` is a compatible system of isomorphisms `α(G_{IJ}) ≅ H⁰(F_{IJ})` between
  the compact-set diagram of A.1.6 and the degree zero homology of the interval `[I, J]` of a
  `K`-diagram `F`, and `PureGluingStatement` is the resulting gluing statement.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R] {X ι : Type} [TopologicalSpace X] [DecidableEq ι]

/-! ### Gluing covers -/

/-- Lemma A.8.2: a gluing cover is a finite family of open sets `(U_I)_{I : Finset ι}` covering `X`
which satisfies (i) `U_I ∩ U_K ⊆ U_J` whenever `I ⊆ J ⊆ K` and (ii) `U_I ∩ U_J ⊆ U_{I ∪ J}`. -/
def gluingCover (U : Finset ι → Set X) : Prop :=
  (∀ I, IsOpen (U I)) ∧ (∀ x : X, ∃ I, x ∈ U I) ∧
  (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → U I ∩ U K ⊆ U J) ∧
  (∀ I J : Finset ι, U I ∩ U J ⊆ U (I ∪ J))

theorem gluingCover.isOpen {U : Finset ι → Set X} (hU : gluingCover U) (I : Finset ι) :
    IsOpen (U I) := hU.1 I

theorem gluingCover.cover {U : Finset ι → Set X} (hU : gluingCover U) (x : X) :
    ∃ I, x ∈ U I := hU.2.1 x

/-- Axiom (i) of a gluing cover. -/
theorem gluingCover.inter_subset {U : Finset ι → Set X} (hU : gluingCover U) {I J K : Finset ι}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) : U I ∩ U K ⊆ U J := hU.2.2.1 I J K hIJ hJK

/-- Axiom (ii) of a gluing cover. -/
theorem gluingCover.inter_subset_union {U : Finset ι → Set X} (hU : gluingCover U) (I J : Finset ι) :
    U I ∩ U J ⊆ U (I ∪ J) := hU.2.2.2 I J

/-- For nested index sets `I ⊆ I' ⊆ J' ⊆ J` the interval `[I', J']` is contained in `[I, J]`, so by
axiom (i) `U_I ∩ U_J ⊆ U_{I'} ∩ U_{J'}`. -/
theorem gluingCover.piece_subset {U : Finset ι → Set X} (hU : gluingCover U)
    {I J I' J' : Finset ι} (h : I ⊆ I') (h' : I' ⊆ J') (h'' : J' ⊆ J) :
    U I ∩ U J ⊆ U I' ∩ U J' :=
  fun _ hx =>
    ⟨hU.2.2.1 I I' J h (Finset.Subset.trans h' h'') hx,
      hU.2.2.1 I' J' J h' h'' ⟨hU.2.2.1 I I' J h (Finset.Subset.trans h' h'') hx, hx.2⟩⟩

/-- The inclusion `j_{IJ} : U_I ∩ U_J ↪ X` of an intersection of gluing sets; it is an open embedding
by `gluingInclusion_isOpenEmbedding`. -/
def gluingInclusion (U : Finset ι → Set X) (I J : Finset ι) :
    C({x : X // x ∈ U I ∩ U J}, X) where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val

theorem gluingInclusion_isOpenEmbedding {U : Finset ι → Set X} (hU : gluingCover U) (I J : Finset ι) :
    Topology.IsOpenEmbedding (gluingInclusion U I J) :=
  ((hU.1 I).inter (hU.1 J)).isOpenEmbedding_subtypeVal

/-! ### Gluing pieces -/

private theorem restrict_twice (D : ModuleDiagram R (Opens X)) {U V W : Opens X} (h : V ≤ U)
    (k : W ≤ V) (s : D.obj U) : D.res V W k (D.res U V h s) = D.res U W (k.trans h) s :=
  ConcreteCategory.congr_hom (D.res_comp U V W h k) s

private theorem zero_on_smaller (D : ModuleDiagram R (Opens X)) {U V W : Opens X} (h : V ≤ U)
    (k : W ≤ V) {s : D.obj U} (hs : D.res U V h s = 0) : D.res U W (k.trans h) s = 0 := by
  rw [← restrict_twice D h k, hs, map_zero]

/-- Sections of `G` over `O` which vanish on a neighbourhood of every point of `O` outside `S`: the
(presheaf of) sections of `G` supported in `S`.  For a sheaf `G` and an open set `S` this is the
extension by zero `j_{S,!} j_S^* G` of A.3.5(ii). -/
def vanishingSubmodule (G : OpenModule R X) (S : Set X) (O : Opens X) : Submodule R ↥(G.obj O) where
  carrier := {s | ∀ y ∈ O.1, y ∉ S → ∃ (V : Opens X) (_ : y ∈ V.1) (hV : V ≤ O), G.res O V hV s = 0}
  add_mem' := by
    intro a b ha hb y hy hS
    obtain ⟨V, hyV, hV, hz⟩ := ha y hy hS
    obtain ⟨W, hyW, hW, hw⟩ := hb y hy hS
    exact ⟨V ⊓ W, ⟨hyV, hyW⟩, inf_le_left.trans hV, by
      rw [map_add, zero_on_smaller G hV inf_le_left hz, zero_on_smaller G hW inf_le_right hw, add_zero]⟩
  zero_mem' := by
    intro y hy _
    exact ⟨O, hy, le_rfl, map_zero _⟩
  smul_mem' := by
    intro r s hs y hy hS
    obtain ⟨V, hyV, hV, hz⟩ := hs y hy hS
    exact ⟨V, hyV, hV, by rw [map_smul, hz, smul_zero]⟩

/-- Sections supported in `S` are supported in any larger set `T ⊇ S`. -/
theorem vanishingSubmodule_mono (G : OpenModule R X) {S T : Set X} (hST : S ⊆ T) (O : Opens X) :
    vanishingSubmodule G S O ≤ vanishingSubmodule G T O := by
  intro s hs y hy hT
  exact hs y hy (fun hyS => hT (hST hyS))

/-- Restriction preserves the property of vanishing near the complement of `S`. -/
theorem vanishingSubmodule_res (G : OpenModule R X) (S : Set X) {O V : Opens X} (h : V ≤ O)
    {s : ↥(G.obj O)} (hs : s ∈ vanishingSubmodule G S O) :
    G.res O V h s ∈ vanishingSubmodule G S V := by
  intro y hy hS
  obtain ⟨W, hyW, hW, hz⟩ := hs y (h hy) hS
  exact ⟨V ⊓ W, ⟨hy, hyW⟩, inf_le_left, by
    rw [restrict_twice G h (inf_le_left : V ⊓ W ≤ V)]
    exact zero_on_smaller G hW (inf_le_right : V ⊓ W ≤ W) hz⟩

/-- Lemma A.8.2: the gluing piece `G_{IJ}`, the (pre)sheaf of sections of `G` supported in `U_I ∩ U_J`
(the extension by zero `j_{IJ,!} j_{IJ}^* G` of A.3.5(ii) when `G` is a sheaf of modules). -/
def gluingPiece (G : OpenModule R X) (U : Finset ι → Set X) (I J : Finset ι) : OpenModule R X where
  obj O := ModuleCat.of R (vanishingSubmodule G (U I ∩ U J) O)
  res O V h := ModuleCat.ofHom
    ((((G.res O V h).hom.comp (vanishingSubmodule G (U I ∩ U J) O).subtype).codRestrict
      (vanishingSubmodule G (U I ∩ U J) V) (fun s => vanishingSubmodule_res G (U I ∩ U J) h s.property)))
  res_id := by
    intro O
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (ConcreteCategory.congr_hom (G.res_id O) s.val)
  res_comp := by
    intro O V W h k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (restrict_twice G h k s.val)

/-- Structure maps of the gluing pieces: for `I ⊆ I' ⊆ J' ⊆ J` one has `U_I ∩ U_J ⊆ U_{I'} ∩ U_{J'}`
by axiom (i), so a section supported in `U_I ∩ U_J` is supported in `U_{I'} ∩ U_{J'}`. -/
def gluingPieceMap (G : OpenModule R X) (U : Finset ι → Set X) (hU : gluingCover U)
    {I J I' J' : Finset ι} (h : I ⊆ I') (h' : I' ⊆ J') (h'' : J' ⊆ J) :
    (gluingPiece G U I J).Hom (gluingPiece G U I' J') where
  app O := ModuleCat.ofHom
    (Submodule.inclusion (vanishingSubmodule_mono G (gluingCover.piece_subset hU h h' h'') O.unop))
  naturality O V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl

/-- The counit `G_{II} → G` on (pre)sheaves: a section of `G` supported in `U_I` is in particular a
section of `G`. -/
def gluingPieceCounit (G : OpenModule R X) (U : Finset ι → Set X) (I : Finset ι) :
    (gluingPiece G U I I).Hom G where
  app O := ModuleCat.ofHom (vanishingSubmodule G (U I ∩ U I) O.unop).subtype
  naturality O V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl

/-- The counit `α(G_{II}) → α(G)` of compact-set diagrams (A.1.6) induced by `gluingPieceCounit`. -/
def gluingCounit (G : OpenModule R X) (U : Finset ι → Set X) (_hU : gluingCover U) (I : Finset ι) :
    (alphaToCompact (gluingPiece G U I I)).Hom (alphaToCompact G) :=
  alphaToCompactMap (gluingPieceCounit G U I)

/-! ### The gluing statement -/

variable [Fintype ι]

/-- Lemma A.8.2: a compatible system of isomorphisms `α(G_{IJ}) ≅ H⁰(F_{IJ})` between the compact-set
diagram of the gluing piece `G_{IJ}` and the degree zero homology of the interval `[I, J]` of the
`K`-diagram `F`, compatible with the structure maps for `I ⊆ I' ⊆ J' ⊆ J`. -/
structure GluingIsos (G : OpenModule R X) (U : Finset ι → Set X) (hU : gluingCover U)
    (F : KDiagram R X (Finset ι)) where
  iso : ∀ (I J : Finset ι) (h : I ⊆ J),
    (alphaToCompact (gluingPiece G U I J)).diagram ≅ (homologyModuleK (F.obj I J h) 0).diagram
  compat : ∀ {I J I' J' : Finset ι} (h : I ⊆ I') (h' : I' ⊆ J') (h'' : J' ⊆ J),
    CategoryTheory.CategoryStruct.comp (alphaToCompactMap (gluingPieceMap G U hU h h' h''))
        (iso I' J' h').hom =
      CategoryTheory.CategoryStruct.comp
        (iso I J (Finset.Subset.trans h (Finset.Subset.trans h' h''))).hom
        (homologyModuleMap
          (F.map (Finset.Subset.trans h (Finset.Subset.trans h' h'')) h' h h'') 0)

/-- Lemma A.8.2 (Pardon, arXiv:1309.2370): if `U` is a gluing cover, `G` a sheaf of `R`-modules,
`F` a homotopy `K`-diagram of complexes which is pure on every interval, and `e` a compatible
system of isomorphisms `α(G_{IJ}) ≅ H⁰(F_{IJ})`, then the totalization of `F` is pure and there is
a unique isomorphism `φ : α(G) ≅ H⁰(F)` of compact-set diagrams whose composition with the
counit `α(G_{II}) → α(G)` is the map `H⁰(F_{II}) → H⁰(F)` induced by `e` and the vertex inclusion. -/
def PureGluingStatement (R : Type) [CommRing R] (X ι : Type) [TopologicalSpace X] [T2Space X]
    [DecidableEq ι] [Fintype ι] : Prop :=
  ∀ (U : Finset ι → Set X) (hU : gluingCover U),
  ∀ (G : OpenModule R X), OpenSheafCondition G →
  ∀ (F : KDiagram R X (Finset ι)), homKDiagram F → pureKDiagram F →
  ∀ e : GluingIsos G U hU F,
    pureK (totalKDiagram F) ∧
    ∃! φ : (alphaToCompact G).diagram ⟶ (homologyModuleK (totalKDiagram F) 0).diagram,
      IsIso φ ∧ ∀ I : Finset ι,
        CategoryTheory.CategoryStruct.comp (gluingCounit G U hU I) φ =
          CategoryTheory.CategoryStruct.comp (e.iso I I (show I ⊆ I by simp)).hom
            (homologyModuleMap (vertexInclK F I) 0)

end ImplicitAtlas.Full.HA
end
