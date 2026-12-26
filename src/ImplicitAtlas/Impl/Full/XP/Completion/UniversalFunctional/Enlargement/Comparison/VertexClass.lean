import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.SliceIso
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

/-!
# Pardon, (5.1.2): vertex slice classes surject onto `H⁰_vir` over a point

For `x` in the regular image of `I`, the classes `c ↦ relVertexClass (sliceChainMap c)` exhaust
the degree zero virtual homology over `{x}` (Proposition 4.3.3 and Lemma A.8.2).  The slice chain
map is a quasi-isomorphism (Lemma 4.3.2).  Gluing the local identifications gives the pure gluing
isomorphism, under which the vertex inclusion of `I` is the stalk inclusion of the vanishing
opens; at a boundary point the target is zero.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.VertexClass

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- The vertex inclusion of `I` is surjective on degree zero homology over a point of the regular
image of `I`. -/
theorem vertex_surjective (B : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable B)
    (e : GA.OrientationIdentification B R O) (he : GA.CompatibleIdentification B R O e)
    (I : Finset ι) (x : X) (hxI : x ∈ B.regularImage I) :
    Function.Surjective (HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram B R h ⟨{x}, isCompact_singleton⟩) I) 0).hom := by
  classical
  have u : GA.NormalProductLaws B R := normalProductLaws ι X d B R
  obtain ⟨θd, -, θ, -, hcont, hcompat⟩ := stalk_data B R h O hlo u e he
  obtain ⟨loc, hzr, -, hcr⟩ := loc_data B R h O hlo θ hcont hcompat
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d B R h hlo
  have hUc : HA.gluingCover B.regularImage := AbsoluteRelative.regular_cover B
  have hS : ∀ I J x, x ∈ outsideFoot B I J ∪ B.boundary ↔
      x ∈ B.boundary ∨ x ∉ B.regularImage I ∩ B.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm]
  have hsub : ∀ I : Finset ι, B.boundary ⊆ outsideFoot B I I ∪ B.boundary :=
    fun I => Set.subset_union_right
  have hclosed : ∀ I : Finset ι, IsClosed (outsideFoot B I I ∪ B.boundary) := fun I =>
    (((B.regularImage_open I).inter (B.regularImage_open I)).isClosed_compl).union
      B.boundary_closed
  have hF : HA.pureKDiagram (AbsoluteRelative.relK B R h) := fun I J hIJ => (hP I J hIJ).1
  let E := relGluing B R h O hUc loc hzr hcr hS
  obtain ⟨-, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O B.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O B.boundary) (AbsoluteRelative.relK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  have hvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialRel B R I I).obj K).homology 0),
      (φ.app (op K)).hom (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
        ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom z := by
    intro I K z
    have hII : I ⊆ I := Finset.Subset.refl I
    have hc : HA.alphaToCompactMap (AbsoluteRelative.pieceIso O B.boundary
            (outsideFoot B I I ∪ B.boundary) B.regularImage I I (hS I I)).inv ≫
          HA.gluingCounit (vanishingOpen O B.boundary) B.regularImage hUc I =
        HA.alphaToCompactMap (coeffInclusion O (hsub I)) := by
      unfold HA.gluingCounit
      rw [← HA.alphaToCompactMap_comp]
      refine congrArg HA.alphaToCompactMap ?_
      apply NatTrans.ext
      funext V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      exact Subtype.ext rfl
    have h1 := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) (hφ I))
      (((E.iso I I hII).inv.app (op K)).hom z)
    have hz' : ((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z) = z :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) (E.iso I I hII).inv_hom_id) z
    have hw : ((E.iso I I hII).inv.app (op K)).hom z =
        ((HA.alphaToCompactMap (AbsoluteRelative.pieceIso O B.boundary
            (outsideFoot B I I ∪ B.boundary) B.regularImage I I (hS I I)).inv).app (op K)).hom
          ((zerothMap (loc I I hII) K).hom z) := rfl
    have hcw := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) hc)
      ((zerothMap (loc I I hII) K).hom z)
    change (φ.app (op K)).hom (((HA.gluingCounit (vanishingOpen O B.boundary) B.regularImage
        hUc I).app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom
        (((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) at h1
    rw [hz', hw] at h1
    exact (congrArg _ hcw.symm).trans h1
  intro w
  by_cases hxb : x ∈ B.boundary
  · have := DiagVanish.stalk_subsingleton O B.boundary x hxb
    have hinj : Function.Injective ((inv φ).app (op ⟨{x}, isCompact_singleton⟩)).hom :=
      (ConcreteCategory.bijective_of_isIso
        ((inv φ).app (op ⟨{x}, isCompact_singleton⟩))).injective
    refine ⟨0, hinj ?_⟩
    exact Subsingleton.elim (α := HA.openStalk (vanishingOpen O B.boundary) x) _ _
  · have hxS : x ∉ outsideFoot B I I ∪ B.boundary := fun hm =>
      ((hS I I x).1 hm).elim hxb (fun h' => h' ⟨hxI, hxI⟩)
    have hco := around_coeffInclusion_bijective O (hsub I) (hclosed I) x hxS
    let Hv := HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram B R h ⟨{x}, isCompact_singleton⟩) I) 0
    have hHv : ∀ z', Hv.hom z' = (φ.app (op ⟨{x}, isCompact_singleton⟩)).hom
        ((HA.aroundStalkMap (coeffInclusion O (hsub I)) {x}).hom
          ((zerothMap (loc I I (Finset.Subset.refl I)) ⟨{x}, isCompact_singleton⟩).hom z')) :=
      fun z' => (hvertex I ⟨{x}, isCompact_singleton⟩ z').symm
    have hHbij : Function.Bijective Hv.hom := by
      have e1 : ⇑Hv.hom = (fun a => (φ.app (op ⟨{x}, isCompact_singleton⟩)).hom a) ∘
          (HA.aroundStalkMap (coeffInclusion O (hsub I)) {x}).hom ∘
          (zerothMap (loc I I (Finset.Subset.refl I)) ⟨{x}, isCompact_singleton⟩).hom :=
        funext hHv
      rw [e1]
      exact (ConcreteCategory.bijective_of_isIso (φ.app (op ⟨{x}, isCompact_singleton⟩))).comp
        (hco.comp (hzr I I _ _))
    exact hHbij.2 w

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (x : X), x ∈ A.regularImage I →
      ∀ hN : (chainIndex (chainShift A)).f (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0,
        Function.Surjective fun c : (sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) =>
          (relVertexClass A R h I ⟨{x}, isCompact_singleton⟩ _ hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c) := by
  intro X _ _ _ ι _ _ d A R _ h O hlo e he I x hxI hN w
  obtain ⟨z, hz⟩ := vertex_surjective A R h O hlo e he I x hxI w
  haveI := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.slice_quasiIso_K A R I h
    ⟨{x}, isCompact_singleton⟩
  have hbij := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))).surjective
  obtain ⟨c, hc⟩ := hbij
    (((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
      (chainIndex (chainShift A)) hN).hom.hom z)
  refine ⟨c, ?_⟩
  dsimp only
  have hc' : (HomologicalComplex.homologyMap (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
      ((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (chainShift A)) hN).hom.hom z := hc
  rw [hc']
  unfold relVertexClass
  rw [ConcreteCategory.comp_apply]
  refine Eq.trans ?_ hz
  congr 1
  exact ConcreteCategory.congr_hom
    ((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
      (chainIndex (chainShift A)) hN).hom_inv_id z

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.VertexClass
