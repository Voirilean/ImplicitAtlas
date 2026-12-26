import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Push
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Formula
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Cech
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas

/-!
Pardon, arXiv:1309.2370v6, Definition 5.1.1 and Lemma 5.2.1.  A subatlas `S` of `A` contained in
`T` is also a subatlas of `A|_T`, and the finite formula (5.1.1) computed in `A|_T` through `S`
agrees with the one computed in `A`: both are the formula of the same atlas, up to the
identification `(A|_T)|_S = A|_S` of iterated restrictions.
-/
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

section Comparison

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem zeroKMap_inverse {F G : HA.KComplex R X} (u : HA.KArrow F G) (v : HA.KArrow G F)
    (h : HA.KArrow.comp u v = HA.KArrow.id F) :
    HA.KArrow.comp (HA.CompactCech.zeroKMap u) (HA.CompactCech.zeroKMap v) =
      HA.KArrow.id (HA.CompactCech.zeroKComplex F) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  have hK : u.app K ≫ v.app K = 𝟙 _ := congrArg (fun a => a.app K) h
  change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (u.app K) 0) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (v.app K) 0) = 𝟙 _
  rw [← CategoryTheory.Functor.map_comp, ← HomologicalComplex.homologyMap_comp, hK,
    HomologicalComplex.homologyMap_id, CategoryTheory.Functor.map_id]

theorem truncKMap_inverse {F G : HA.KComplex R X} (u : HA.KArrow F G) (v : HA.KArrow G F)
    (h : HA.KArrow.comp u v = HA.KArrow.id F) :
    HA.KArrow.comp (HA.CompactCech.truncKMap u) (HA.CompactCech.truncKMap v) =
      HA.KArrow.id (HA.CompactCech.truncKComplex F) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  have hK : u.app K ≫ v.app K = 𝟙 _ := congrArg (fun a => a.app K) h
  exact (HomologicalComplex.truncGEMap_comp (u.app K) (v.app K)
      (ComplexShape.embeddingUpIntGE 0)).symm.trans
    ((congrArg (fun f => HomologicalComplex.truncGEMap f (ComplexShape.embeddingUpIntGE 0))
      hK).trans (HomologicalComplex.truncGEMap_id _ _))

open ImplicitAtlas.Full.HA.CompactCech.PairConnect in
/-- The square of (A.5.3) is transported along an isomorphism of K-complexes. -/
theorem comparisonSquare_transport {F F' G : HA.KComplex R X} (u : HA.KArrow F' F)
    (v : HA.KArrow F F') (huv : HA.KArrow.comp u v = HA.KArrow.id F')
    (hvu : HA.KArrow.comp v u = HA.KArrow.id F) (j : HA.KArrow (HA.degreeZero F) G) (q : ℤ)
    (c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.CompactCech.compactCechH G q)
    (hc : comparisonSquare F G j q c)
    (c' : (F'.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.CompactCech.compactCechH G q)
    (hc' : ∀ z, c' z = c ((HomologicalComplex.homologyMap
      (u.app ⟨Set.univ, isCompact_univ⟩) q).hom z)) :
    comparisonSquare F' G (HA.KArrow.comp (HA.CompactCech.zeroKMap u) j) q c' := by
  intro z
  obtain ⟨w', e1, e2⟩ := hc ((HomologicalComplex.homologyMap
    (u.app ⟨Set.univ, isCompact_univ⟩) q).hom z)
  obtain ⟨w, hw⟩ := (HA.CompactCech.coefficient_bijective_of_inverse
    (HA.CompactCech.zeroKMap u) (HA.CompactCech.zeroKMap v)
    (zeroKMap_inverse u v huv) (zeroKMap_inverse v u hvu) q).2 w'
  refine ⟨w, ?_, ?_⟩
  · apply (HA.CompactCech.coefficient_bijective_of_inverse
      (HA.CompactCech.truncKMap u) (HA.CompactCech.truncKMap v)
      (truncKMap_inverse u v huv) (truncKMap_inverse v u hvu) q).1
    refine (zero_natural u q w).symm.trans ((congrArg _ hw).trans (e1.trans ?_))
    exact (congrArg _ (augment_natural u q z).symm).trans (trunc_natural u q _).symm
  · refine (congrArg (fun f => f w) (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroKMap u) j q)).trans ?_
    exact (congrArg _ hw).trans (e2.trans (hc' z).symm)

end Comparison

section Inverse

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : ImplicitAtlas.Full.GA.Atlas X ι d} {Q : ImplicitAtlas.Full.GA.Atlas X κ d}
  (φ : AtlasMap P Q) (hs : SuppIff φ) (R : Type) [CommRing R]
  (hP : ImplicitAtlas.Full.GA.UnitsAt P.lab R) (hQ : ImplicitAtlas.Full.GA.UnitsAt Q.lab R)
  (hinv : DeformInverse φ)

def phiInv : HA.KArrow (virtualRel Q R hQ) (virtualRel P R hP) where
  app K :=
    haveI := phi_isIso φ hs R hP hQ hinv K
    inv ((phi φ hs R hP hQ).app K)
  naturality K L h := by
    haveI := phi_isIso φ hs R hP hQ hinv K
    haveI := phi_isIso φ hs R hP hQ hinv L
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact ((phi φ hs R hP hQ).naturality K L h).symm

theorem phi_phiInv :
    HA.KArrow.comp (phi φ hs R hP hQ) (phiInv φ hs R hP hQ hinv) =
      HA.KArrow.id (virtualRel P R hP) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  haveI := phi_isIso φ hs R hP hQ hinv K
  exact IsIso.hom_inv_id ((phi φ hs R hP hQ).app K)

theorem phiInv_phi :
    HA.KArrow.comp (phiInv φ hs R hP hQ hinv) (phi φ hs R hP hQ) =
      HA.KArrow.id (virtualRel Q R hQ) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  haveI := phi_isIso φ hs R hP hQ hinv K
  exact IsIso.inv_hom_id ((phi φ hs R hP hQ).app K)

end Inverse

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The finite formula (5.1.1) through `S` computed in `A` is the one computed in `A|_T`. -/
theorem enlargementReindex :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
      (O : ImplicitAtlas.Full.GA.OrientationSystem X R),
      ImplicitAtlas.Full.GA.LocallyOrientable A →
      ∀ e : ImplicitAtlas.Full.GA.ChartIdentification A R O,
        ImplicitAtlas.Full.GA.CompatibleIdentification A R O e →
        ∀ (S T : Finset ι) (hS : ImplicitAtlas.Full.GA.CoversBy A (↑S : Set ι)), S ⊆ T →
          ∀ (hv : ImplicitAtlas.Full.GA.RestrictionValid A (↑T : Set ι))
            (v : ImplicitAtlas.Full.HA.CompactCech.compactCechH
              (ImplicitAtlas.Full.VA.orientationComplex O A.boundary) d →ₗ[R] R),
            ImplicitAtlas.Full.VA.finiteFormula A R h O e S hS v →
              ∃ hS' : ImplicitAtlas.Full.GA.CoversBy (A.restrict (↑T : Set ι) hv)
                  (↑(S.subtype (fun a => a ∈ (↑T : Set ι))) : Set ↥(↑T : Set ι)),
                ImplicitAtlas.Full.VA.finiteFormula (A.restrict (↑T : Set ι) hv) R
                  (ImplicitAtlas.Full.VA.unitsAt_restrict A (↑T : Set ι) hv R h) O
                  (ImplicitAtlas.Full.VA.restrictFrames A (↑T : Set ι) hv R O e)
                  (S.subtype (fun a => a ∈ (↑T : Set ι))) hS' v := by
  intro X _ _ _ ι _ d A R _ h O _ e _ S T hS hST hv v hfin
  obtain ⟨hvS, u, j, c, τ, hj, hc, hτ, hval⟩ := hfin
  have hS' : ImplicitAtlas.Full.GA.CoversBy (A.restrict (↑T : Set ι) hv)
      (↑(sub S T) : Set ↥(↑T : Set ι)) := by
    intro x
    obtain ⟨J, hJ, y, hy, hf⟩ := hS x
    have hJT : (↑J : Set ι) ⊆ (↑T : Set ι) := fun a ha => hST (hJ ha)
    refine ⟨J.subtype (fun a => a ∈ (↑T : Set ι)), fun a ha => ?_, ?_⟩
    · exact Finset.mem_coe.2 ((mem_sub S T a).2
        (hJ (Finset.mem_coe.2 (Finset.mem_subtype.1 (Finset.mem_coe.1 ha)))))
    · have moved : ∀ K : Finset ι, K = J → ∃ z ∈ A.charts.reg K,
          ImplicitAtlas.Full.GA.Foot A.transitions ∅ K z (A.base x) := by
        intro K hK
        subst hK
        exact ⟨y, hy, hf⟩
      have hup : ImplicitAtlas.Full.GA.upSet (↑T : Set ι)
          (J.subtype (fun a => a ∈ (↑T : Set ι))) = J := by
        ext b
        rw [ImplicitAtlas.Full.GA.mem_upSet]
        exact ⟨fun ⟨_, hb⟩ => Finset.mem_subtype.1 hb,
          fun hb => ⟨hJT hb, Finset.mem_subtype.2 hb⟩⟩
      obtain ⟨z, hz, hzf⟩ := moved _ hup
      exact ⟨z, hz, (ImplicitAtlas.Full.GA.foot_restrict_iff A.transitions ∅ _ z _).2 hzf⟩
  have hv' : ImplicitAtlas.Full.GA.RestrictionValid (A.restrict (↑T : Set ι) hv)
      (↑(sub S T) : Set ↥(↑T : Set ι)) :=
    ImplicitAtlas.Full.GA.restrictionValid_of_isSubatlas _ hS'
  have hP : ImplicitAtlas.Full.GA.UnitsAt (atlasT A S T hv hv').lab R :=
    unitsAt_restrict (A.restrict (↑T : Set ι) hv) _ hv' R (unitsAt_restrict A (↑T : Set ι) hv R h)
  have hQ : ImplicitAtlas.Full.GA.UnitsAt (atlasS A S hvS).lab R :=
    unitsAt_restrict A (↑S : Set ι) hvS R h
  have hs := fwd_supp A S T hST hv hvS hv'
  have hinv := fwd_inverse A S T hST hv hvS hv'
  have uP := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    _ X d (atlasT A S T hv hv') R
  haveI := phi_isIso (fwd A S T hST hv hvS hv') hs R hP hQ hinv (fullSupport X)
  haveI : IsIso (HomologicalComplex.homologyMap
      ((phi (fwd A S T hST hv hvS hv') hs R hP hQ).app (fullSupport X)) d) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
      (ComplexShape.up ℤ) d).map ((phi (fwd A S T hST hv hvS hv') hs R hP hQ).app
        (fullSupport X))))
  refine ⟨hS', hv', uP,
    HA.KArrow.comp (HA.CompactCech.zeroKMap (phi (fwd A S T hST hv hvS hv') hs R hP hQ)) j,
    (asIso (HomologicalComplex.homologyMap
      ((phi (fwd A S T hST hv hvS hv') hs R hP hQ).app (fullSupport X)) d)).toLinearEquiv.trans c,
    τ ∘ₗ (HomologicalComplex.homologyMap
      (vectorTransport (finU (fwd A S T hST hv hvS hv')) R) 0).hom, ?_, ?_, ?_, ?_⟩
  · exact formula_fwd A S T hST hv hvS hv' R hP hQ O e u uP j hj _
      (fun K => zerothMap_comp_apply R (phi (fwd A S T hST hv hvS hv') hs R hP hQ) j K)
  · exact comparisonSquare_transport (phi (fwd A S T hST hv hvS hv') hs R hP hQ)
      (phiInv (fwd A S T hST hv hvS hv') hs R hP hQ hinv)
      (phi_phiInv (fwd A S T hST hv hvS hv') hs R hP hQ hinv)
      (phiInv_phi (fwd A S T hST hv hvS hv') hs R hP hQ hinv) j d c hc _ (fun _ => rfl)
  · exact obstructionTrace_natural (fwd A S T hST hv hvS hv') R τ hτ
  · refine hval.trans (LinearMap.ext fun z => ?_)
    let I := (asIso (HomologicalComplex.homologyMap
      ((phi (fwd A S T hST hv hvS hv') hs R hP hQ).app (fullSupport X)) d)).toLinearEquiv
    have n := virtualPushClass_natural (fwd A S T hST hv hvS hv') hs R hP hQ (I.symm (c.symm z))
    exact congrArg τ ((congrArg (ImplicitAtlas.Full.VA.virtualPushClass (atlasS A S hvS) R hQ)
      (I.apply_symm_apply (c.symm z)).symm).trans n)

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
end
