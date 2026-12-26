import ImplicitAtlas.Specs.Full.XP.GeneralComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Gluing
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.PureGluingDescent.Basic

/-!
# Pardon, Theorem 4.3.4 for finite atlases

The virtual cochain presheaves are homotopy colimits of the partial complexes. Each partial
complex is pure (4.3.1) and its degree zero homology is the sheaf of compactly supported sections
of the orientation sheaf on the regular images (4.3.1)–(4.3.2), compatibly with the weighted
transfers. Lemma A.8.2 gives purity of the colimit and Proposition A.5.4 the comparison.
-/

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative

/-! ## The gluing pieces of a sheaf of sections vanishing on a set -/

section Sheaf

variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : GA.OrientationSystem X R)

theorem vanishingOpen_sheaf (B : Set X) : HA.OpenSheafCondition (VA.vanishingOpen O B) := by
  intro α U s hs
  have hs' : ∀ a b, O.openModule.res (U a) (U a ⊓ U b) inf_le_left
        (s a : ↥(VA.vanishingSubmodule O B (U a))).1 =
      O.openModule.res (U b) (U a ⊓ U b) inf_le_right
        (s b : ↥(VA.vanishingSubmodule O B (U b))).1 :=
    fun a b => congrArg Subtype.val (hs a b)
  obtain ⟨t, ht, huniq⟩ := O.sheaf α U (fun a => (s a : ↥(VA.vanishingSubmodule O B (U a))).1) hs'
  have htmem : t ∈ VA.vanishingSubmodule O B (⨆ a, U a) := by
    intro x hx hB
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
    rw [← HA.openGerm_res O.openModule (le_iSup U a) x ha t, ht a]
    exact (s a : ↥(VA.vanishingSubmodule O B (U a))).2 x ha hB
  refine ⟨(⟨t, htmem⟩ : ↥(VA.vanishingSubmodule O B (⨆ a, U a))),
    fun a => Subtype.ext (ht a), fun t' ht' => Subtype.ext ?_⟩
  exact huniq (t' : ↥(VA.vanishingSubmodule O B (⨆ a, U a))).1
    (fun a => congrArg Subtype.val (ht' a))

theorem mem_piece_iff (B T S : Set X) (hS : ∀ x, x ∈ S ↔ x ∈ B ∨ x ∉ T) (V : Opens X)
    (s : ↥(VA.vanishingSubmodule O B V)) :
    (s : (VA.vanishingOpen O B).obj V) ∈ HA.vanishingSubmodule (VA.vanishingOpen O B) T V ↔
      s.1 ∈ VA.vanishingSubmodule O S V := by
  constructor
  · intro h x hx hxS
    rcases (hS x).1 hxS with hB | hT
    · exact s.2 x hx hB
    · obtain ⟨W, hxW, hW, hz⟩ := h x hx hT
      have hz' : O.openModule.res V W hW s.1 = 0 := congrArg Subtype.val hz
      rw [← HA.openGerm_res O.openModule hW x hxW s.1, hz']
      exact map_zero (HA.openGerm O.openModule W x hxW).hom
  · intro h y hy hyT
    have h0 := h y hy ((hS y).2 (Or.inr hyT))
    obtain ⟨W, hyW, hW, hz⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule V y hy s.1).1 h0
    exact ⟨W, hyW, hW, Subtype.ext hz⟩

variable {ι : Type}

/-- The gluing piece of the sections vanishing on `B` is the sheaf of sections vanishing on
`B` and outside `U_I ∩ U_J`. -/
def pieceIso (B S : Set X) (U : Finset ι → Set X) (I J : Finset ι)
    (hS : ∀ x, x ∈ S ↔ x ∈ B ∨ x ∉ U I ∩ U J) :
    (HA.gluingPiece (VA.vanishingOpen O B) U I J).diagram ≅ (VA.vanishingOpen O S).diagram :=
  NatIso.ofComponents (fun V =>
    ({ toFun := fun s => ⟨s.1.1, (mem_piece_iff O B _ S hS V.unop s.1).1 s.2⟩
       invFun := fun t => ⟨⟨t.1, fun x hx hB => t.2 x hx ((hS x).2 (Or.inl hB))⟩,
          (mem_piece_iff O B _ S hS V.unop _).2 t.2⟩
       left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
       right_inv := fun _ => Subtype.ext rfl
       map_add' := fun _ _ => Subtype.ext rfl
       map_smul' := fun _ _ => Subtype.ext rfl } :
      ↥(HA.vanishingSubmodule (VA.vanishingOpen O B) (U I ∩ U J) V.unop) ≃ₗ[R]
        ↥(VA.vanishingSubmodule O S V.unop)).toModuleIso)
    (fun _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact Subtype.ext rfl)

def alphaIso {F G : HA.OpenModule R X} (e : F.diagram ≅ G.diagram) :
    (HA.alphaToCompact F).diagram ≅ (HA.alphaToCompact G).diagram where
  hom := HA.alphaToCompactMap e.hom
  inv := HA.alphaToCompactMap e.inv
  hom_inv_id := by rw [← HA.alphaToCompactMap_comp, e.hom_inv_id, HA.alphaToCompactMap_id]
  inv_hom_id := by rw [← HA.alphaToCompactMap_comp, e.inv_hom_id, HA.alphaToCompactMap_id]

end Sheaf

/-! ## The degree zero identification as an isomorphism of compact-set diagrams -/

section Zeroth

variable {X R : Type} [TopologicalSpace X] [CommRing R]

theorem zerothMap_res {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (K L : KSet X)
    (hKL : L.1 ⊆ K.1) :
    HomologicalComplex.homologyMap (F.res K L hKL) 0 ≫ VA.zerothMap j L =
      VA.zerothMap j K ≫ G.res K L hKL := by
  have e := congrArg (fun φ => φ.f 0) (j.naturality K L hKL)
  change ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (HomologicalComplex.homologyMap (F.res K L hKL) 0)).f 0 ≫ (j.app L).f 0 =
    (j.app K).f 0 ≫ ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (G.res K L hKL)).f 0 at e
  rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self] at e
  have e' := congrArg (fun φ =>
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫ φ ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj L)).hom) e
  simpa only [VA.zerothMap, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using e'

def zerothIso {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (hj : VA.ZerothIso j) :
    (HA.homologyModuleK F 0).diagram ≅ G.diagram :=
  NatIso.ofComponents (fun K =>
    haveI := (ConcreteCategory.isIso_iff_bijective (VA.zerothMap j K.unop)).2 (hj K.unop)
    asIso (VA.zerothMap j K.unop))
    (fun {K L} f => zerothMap_res j K.unop L.unop (leOfHom f.unop))

end Zeroth

/-! ## Purity of the colimit -/

section Gluing

variable {X : Type} [TopologicalSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
  {R : Type} [CommRing R] (O : GA.OrientationSystem X R)

theorem pure_of_data (U : Finset ι → Set X) (hU : HA.gluingCover U) (B : Set X)
    (S : Finset ι → Finset ι → Set X) (hS : ∀ I J x, x ∈ S I J ↔ x ∈ B ∨ x ∉ U I ∩ U J)
    (F : HA.KDiagram R X (Finset ι)) (hF : HA.pureKDiagram F)
    (loc : ∀ I J : Finset ι, ∀ h : I ⊆ J,
      HA.KArrow (HA.degreeZero (F.obj I J h)) (VA.orientationComplex O (S I J)))
    (hloc : ∀ I J (h : I ⊆ J), VA.ZerothIso (loc I J h))
    (hcomp : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
      (hsub : S I' J' ⊆ S I J) (K : KSet X) (z : ((F.obj I J hIJ).obj K).homology 0),
      VA.zerothMap (loc I' J' b) K
          (HomologicalComplex.homologyMap ((F.map hIJ b a c).app K) 0 z) =
        (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K)
          (VA.zerothMap (loc I J hIJ) K z)) :
    HA.pureK (HA.totalKDiagram F) := by
  have e : HA.GluingIsos (VA.vanishingOpen O B) U hU F :=
    { iso := fun I J h => alphaIso (pieceIso O B (S I J) U I J (hS I J)) ≪≫
        (zerothIso (loc I J h) (hloc I J h)).symm
      compat := by
        intro I J I' J' h h' h''
        have hsub : S I' J' ⊆ S I J := fun x hx => (hS I J x).2
          (((hS I' J' x).1 hx).imp_right
            (fun hn hm => hn (hU.piece_subset h h' h'' hm)))
        have hpm : HA.gluingPieceMap (VA.vanishingOpen O B) U hU h h' h'' ≫
              (pieceIso O B (S I' J') U I' J' (hS I' J')).hom =
            (pieceIso O B (S I J) U I J (hS I J)).hom ≫ VA.coeffInclusion O hsub := by
          apply NatTrans.ext
          funext V
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro s
          exact Subtype.ext rfl
        have hz : (zerothIso (loc I J (h.trans (h'.trans h''))) (hloc I J _)).hom ≫
              HA.alphaToCompactMap (VA.coeffInclusion O hsub) =
            HA.homologyModuleMap (F.map (h.trans (h'.trans h'')) h' h h'') 0 ≫
              (zerothIso (loc I' J' h') (hloc I' J' h')).hom := by
          apply NatTrans.ext
          funext K
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          exact (hcomp I J I' J' h h' h'' (h.trans (h'.trans h'')) hsub K.unop z).symm
        have hz' : HA.alphaToCompactMap (VA.coeffInclusion O hsub) ≫
              (zerothIso (loc I' J' h') (hloc I' J' h')).inv =
            (zerothIso (loc I J (h.trans (h'.trans h''))) (hloc I J _)).inv ≫
              HA.homologyModuleMap (F.map (h.trans (h'.trans h'')) h' h h'') 0 := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact hz
        change HA.alphaToCompactMap (HA.gluingPieceMap (VA.vanishingOpen O B) U hU h h' h'') ≫
            (HA.alphaToCompactMap (pieceIso O B (S I' J') U I' J' (hS I' J')).hom ≫
              (zerothIso (loc I' J' h') (hloc I' J' h')).inv) =
          (HA.alphaToCompactMap (pieceIso O B (S I J) U I J (hS I J)).hom ≫
              (zerothIso (loc I J (h.trans (h'.trans h''))) (hloc I J _)).inv) ≫
            HA.homologyModuleMap (F.map (h.trans (h'.trans h'')) h' h h'') 0
        rw [← Category.assoc, ← HA.alphaToCompactMap_comp, hpm, HA.alphaToCompactMap_comp,
          Category.assoc, Category.assoc, hz'] }
  exact (HA.PureGluingProof.pureGluing R X ι U hU _ (vanishingOpen_sheaf O B) F
    (fun a b hab => (hF a b hab).1) hF e).1

end Gluing

/-! ## The two virtual cochain presheaves -/

section Atlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

def relK : HA.KDiagram R X (Finset ι) where
  obj I J _ := VA.partialRel A R I J
  map e e' a b :=
    { app := fun K => (VA.relDiagram A R h K).map e e' a b
      naturality := fun K L hKL => ((VA.relDiagramRes A R h K L hKL).naturality e e' a b).symm }
  map_id K _ _ e := (VA.relDiagram A R h K).map_id e
  map_comp K _ _ _ _ _ _ e e' e'' a b c f := (VA.relDiagram A R h K).map_comp e e' e'' a b c f

def absK : HA.KDiagram R X (Finset ι) where
  obj I J _ := VA.partialAbs A R I J
  map e e' a b :=
    { app := fun K => (VA.absDiagram A R h K).map e e' a b
      naturality := fun K L hKL => ((VA.absDiagramRes A R h K L hKL).naturality e e' a b).symm }
  map_id K _ _ e := (VA.absDiagram A R h K).map_id e
  map_comp K _ _ _ _ _ _ e e' e'' a b c f := (VA.absDiagram A R h K).map_comp e e' e'' a b c f

theorem regular_cover : HA.gluingCover A.regularImage := by
  refine ⟨A.regularImage_open, A.cover, ?_, ?_⟩
  · rintro I J K hIJ hJK x ⟨⟨y, hy, p⟩, ⟨z, _, q⟩⟩
    obtain ⟨w', _, p'⟩ := (A.compatible.2.1 ∅ J K (Finset.empty_subset J) hJK z (A.base x)).1 q
    obtain ⟨w, hw⟩ := TerminalAtlas.OrientationExistence.lift_over A hIJ ⟨y, hy⟩ p
      (TerminalAtlas.OrientationExistence.mem_foot_of_over A p')
    exact ⟨w.val, w.property, TerminalAtlas.OrientationExistence.over_of_foot A hIJ hw p⟩
  · rintro I J x ⟨⟨y, hy, p⟩, ⟨z, hz, q⟩⟩
    obtain ⟨w, hw⟩ := TerminalAtlas.OrientationExistence.good_union A (x := x) (I := I) (J := J)
      ⟨⟨y, hy⟩, p⟩ ⟨⟨z, hz⟩, q⟩
    exact ⟨w.val, w.property, hw⟩

end Atlas

theorem proved : ImplicitAtlas.Full.XP.absoluteAndRelative := by
  intro X _ _ _ ι _ _ d A R _ h hlo
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R h hlo
  obtain ⟨O, hO⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists ι X d A R h hlo
  obtain ⟨⟨locr, hzr, hcr⟩, ⟨loca, hza, hca⟩⟩ :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientation.proved X ι d A R h O hlo hO
  have hrel : HA.pureK (VA.virtualRel A R h) :=
    pure_of_data O A.regularImage (regular_cover A) A.boundary
      (fun I J => VA.outsideFoot A I J ∪ A.boundary)
      (fun I J x => by simp only [VA.outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm])
      (relK A R h) (fun I J hIJ => (hP I J hIJ).1) locr hzr hcr
  have habs : HA.pureK (VA.virtualAbs A R h) :=
    pure_of_data O A.regularImage (regular_cover A) ∅
      (fun I J => VA.outsideFoot A I J)
      (fun I J x => by simp only [VA.outsideFoot, Set.mem_empty_iff_false, false_or,
        Set.mem_compl_iff])
      (absK A R h) (fun I J hIJ => (hP I J hIJ).2) loca hza hca
  have hc : ∀ F : HA.KComplex R X, HA.pureK F → HA.comparison F :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X
  exact ⟨habs, hrel, hc _ habs, hc _ hrel⟩

end ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative
end
