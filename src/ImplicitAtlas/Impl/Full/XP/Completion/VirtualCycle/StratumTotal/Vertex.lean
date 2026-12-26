import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Points

/-! At a point of `regularImage I` the inclusion of the vertex `(I, I)` into the total complex
is bijective on degree zero cohomology. -/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA ImplicitAtlas.Impl.Full.XP.Completion
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

variable {X R : Type} [TopologicalSpace X] [CommRing R] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (B : GA.Atlas X ι d) (h : GA.UnitsAt B.lab R)

theorem vertex_abs_bij (hlo : GA.LocallyOrientable B) (I : Finset ι) (y : X)
    (hy : y ∈ B.regularImage I) :
    Function.Bijective (HomologicalComplex.homologyMap
      (HA.vertexIncl (absDiagram B R h ⟨{y}, isCompact_singleton⟩) I) 0).hom := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨loc, hzr, hcr, -⟩ := AbsoluteIdentification.abs_data B R h O hlo u e he
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d B R h hlo
  have hUc : HA.gluingCover B.regularImage := AbsoluteRelative.regular_cover B
  have hS : ∀ I J x, x ∈ outsideFoot B I J ↔
      x ∈ (∅ : Set X) ∨ x ∉ B.regularImage I ∩ B.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_empty_iff_false, false_or, Set.mem_compl_iff]
  have hsub : (∅ : Set X) ⊆ outsideFoot B I I := Set.empty_subset _
  have hclosed : IsClosed (outsideFoot B I I) :=
    ((B.regularImage_open I).inter (B.regularImage_open I)).isClosed_compl
  have hF : HA.pureKDiagram (AbsoluteRelative.absK B R h) := fun I J hIJ => (hP I J hIJ).2
  let E := AbsoluteIdentification.absGluing B R h O hUc loc hzr hcr hS
  obtain ⟨hpure, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O ∅)
    (AbsoluteRelative.vanishingOpen_sheaf O ∅) (AbsoluteRelative.absK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  let K : KSet X := ⟨{y}, isCompact_singleton⟩
  have hII : I ⊆ I := Finset.Subset.refl I
  have hvertex : ∀ z : ((partialAbs B R I I).obj K).homology 0,
      (φ.app (op K)).hom (((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom
        ((zerothMap (loc I I hII) K).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram B R h K) I) 0).hom z := by
    intro z
    have hc : HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
            (outsideFoot B I I) B.regularImage I I (hS I I)).inv ≫
          HA.gluingCounit (vanishingOpen O ∅) B.regularImage hUc I =
        HA.alphaToCompactMap (coeffInclusion O hsub) := by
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
        ((HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
            (outsideFoot B I I) B.regularImage I I (hS I I)).inv).app (op K)).hom
          ((zerothMap (loc I I hII) K).hom z) := rfl
    have hcw := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) hc)
      ((zerothMap (loc I I hII) K).hom z)
    change (φ.app (op K)).hom (((HA.gluingCounit (vanishingOpen O ∅) B.regularImage
        hUc I).app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram B R h K) I) 0).hom
        (((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) at h1
    rw [hz', hw] at h1
    exact (congrArg _ hcw.symm).trans h1
  have b1 : Function.Bijective (zerothMap (loc I I hII) K).hom := hzr I I hII K
  have hyS : y ∉ outsideFoot B I I := fun h' => h' ⟨hy, hy⟩
  have b2 : Function.Bijective
      ((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom :=
    PartialOrientationStalk.around_coeffInclusion_bijective O hsub hclosed y hyS
  have b3 : Function.Bijective (φ.app (op K)).hom :=
    (ConcreteCategory.isIso_iff_bijective (φ.app (op K))).1 inferInstance
  have e : ⇑(HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram B R h K) I) 0).hom =
      ⇑(φ.app (op K)).hom ∘ ⇑((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom ∘
        ⇑(zerothMap (loc I I hII) K).hom := funext fun z => (hvertex z).symm
  show Function.Bijective
    (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram B R h K) I) 0).hom
  rw [e]
  exact b3.comp (b2.comp b1)

theorem vertex_rel_bij (hlo : GA.LocallyOrientable B) (I : Finset ι) (y : X)
    (hy : y ∈ B.regularImage I) (hyb : y ∉ B.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram B R h ⟨{y}, isCompact_singleton⟩) I) 0).hom := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨θd, hdesc, θ, hdiag, hcont, hcompat⟩ :=
    UniversalFunctional.stalk_data B R h O hlo u e he
  obtain ⟨loc, hzr, hval, hcr⟩ := UniversalFunctional.loc_data B R h O hlo θ hcont hcompat
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d B R h hlo
  have hUc : HA.gluingCover B.regularImage := AbsoluteRelative.regular_cover B
  have hS : ∀ I J x, x ∈ outsideFoot B I J ∪ B.boundary ↔
      x ∈ B.boundary ∨ x ∉ B.regularImage I ∩ B.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm]
  have hsub : B.boundary ⊆ outsideFoot B I I ∪ B.boundary := Set.subset_union_right
  have hclosed : IsClosed (outsideFoot B I I ∪ B.boundary) :=
    (((B.regularImage_open I).inter (B.regularImage_open I)).isClosed_compl).union
      (boundary_closed B)
  have hF : HA.pureKDiagram (AbsoluteRelative.relK B R h) := fun I J hIJ => (hP I J hIJ).1
  let E := UniversalFunctional.relGluing B R h O hUc loc hzr hcr hS
  obtain ⟨hpure, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O B.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O B.boundary) (AbsoluteRelative.relK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  let K : KSet X := ⟨{y}, isCompact_singleton⟩
  have hII : I ⊆ I := Finset.Subset.refl I
  have hvertex : ∀ z : ((partialRel B R I I).obj K).homology 0,
      (φ.app (op K)).hom (((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom
        ((zerothMap (loc I I hII) K).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom z := by
    intro z
    have hc : HA.alphaToCompactMap (AbsoluteRelative.pieceIso O B.boundary
            (outsideFoot B I I ∪ B.boundary) B.regularImage I I (hS I I)).inv ≫
          HA.gluingCounit (vanishingOpen O B.boundary) B.regularImage hUc I =
        HA.alphaToCompactMap (coeffInclusion O hsub) := by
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
  have b1 : Function.Bijective (zerothMap (loc I I hII) K).hom := hzr I I hII K
  have hyS : y ∉ outsideFoot B I I ∪ B.boundary := fun h' =>
    h'.elim (fun h'' => h'' ⟨hy, hy⟩) hyb
  have b2 : Function.Bijective
      ((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom :=
    PartialOrientationStalk.around_coeffInclusion_bijective O hsub hclosed y hyS
  have b3 : Function.Bijective (φ.app (op K)).hom :=
    (ConcreteCategory.isIso_iff_bijective (φ.app (op K))).1 inferInstance
  have e : ⇑(HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom =
      ⇑(φ.app (op K)).hom ∘ ⇑((HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)).hom ∘
        ⇑(zerothMap (loc I I hII) K).hom := funext fun z => (hvertex z).symm
  show Function.Bijective
    (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom
  rw [e]
  exact b3.comp (b2.comp b1)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
