import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.HA.PureStalkGluing.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Basic

/-!
# `H⁰(partialRel I J)` as compact sections of `o` vanishing off the footprint (Pardon (4.3.2))

The stalk isomorphisms of `PartialOrientationStalk` glue (`PureStalkGluing`) because the partial
complex is pure (`PartialPurity`) and the vanishing sections form a sheaf.  Compatibility with the
weighted transfers is checked on stalks.
-/

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel

theorem vanishing_sheaf {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) :
    HA.OpenSheafCondition (ImplicitAtlas.Full.VA.vanishingOpen O B) := by
  intro A U s hs
  have hs' : ∀ a b, (O.openModule.res (U a) (U a ⊓ U b) inf_le_left).hom (s a).val =
      (O.openModule.res (U b) (U a ⊓ U b) inf_le_right).hom (s b).val :=
    fun a b => congrArg Subtype.val (hs a b)
  obtain ⟨t, ht, huniq⟩ := O.sheaf A U (fun a => (s a).val) hs'
  have htv : t ∈ ImplicitAtlas.Full.VA.vanishingSubmodule O B (⨆ a, U a) := by
    intro x hx hB
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
    have e := ConcreteCategory.congr_hom (C := ModuleCat R)
      (show O.openModule.res (⨆ a, U a) (U a) (le_iSup U a) ≫
          HA.openGerm O.openModule (U a) x ha =
        HA.openGerm O.openModule (⨆ a, U a) x hx from
          ModuleCat.hom_ext (LinearMap.ext fun w =>
            HA.openGerm_res O.openModule (le_iSup U a) x ha w)) t
    refine e.symm.trans ?_
    change (HA.openGerm O.openModule (U a) x ha).hom
      ((O.openModule.res _ (U a) (le_iSup U a)).hom t) = 0
    rw [ht a]
    exact (s a).property x ha hB
  exact ⟨⟨t, htv⟩, fun a => Subtype.ext (ht a),
    fun t' ht' => Subtype.ext (huniq t'.val fun a => congrArg Subtype.val (ht' a))⟩

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A → GA.IsOrientation A R O →
      ∃ loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (VA.partialRel A R I J))
          (VA.orientationComplex O (VA.outsideFoot A I J ∪ A.boundary)),
        (∀ I J (hIJ : I ⊆ J), VA.ZerothIso (loc I J hIJ)) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : VA.outsideFoot A I' J' ∪ A.boundary ⊆ VA.outsideFoot A I J ∪ A.boundary)
          (K : ImplicitAtlas.KSet X) (z : ((VA.partialRel A R I J).obj K).homology 0),
          VA.zerothMap (loc I' J' b) K
              (HomologicalComplex.homologyMap
                (VA.transitionWeight A.lab R h J J' • (VA.relTransfer A R I J a b c).app K) 0 z) =
            (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K)
              (VA.zerothMap (loc I J hIJ) K z)) := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo hO
  classical
  obtain ⟨θ, hcont, hcompat⟩ :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.proved X ι d A R hU O hlo hO
  have glue := fun (I J : Finset ι) (hIJ : I ⊆ J) =>
    ImplicitAtlas.Impl.Full.HA.PureStalkGluing.proved R X (VA.partialRel A R I J)
      (VA.vanishingOpen O (VA.outsideFoot A I J ∪ A.boundary))
      (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I J hIJ).1
      (vanishing_sheaf O _) (θ I J hIJ) (hcont I J hIJ)
  choose loc hz hval hsep using glue
  refine ⟨loc, hz, ?_⟩
  intro I J I' J' a b c hIJ hsub K z
  apply hsep I' J' b K
  intro x hx
  have hsx : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
  have hnat : (HA.resH (VA.partialRel A R I' J') 0 K ⟨{x}, isCompact_singleton⟩ hsx).hom
        ((HomologicalComplex.homologyMap
          (VA.transitionWeight A.lab R hU J J' • (VA.relTransfer A R I J a b c).app K) 0).hom z) =
      (HomologicalComplex.homologyMap
        (VA.transitionWeight A.lab R hU J J' •
          (VA.relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom
        ((HA.resH (VA.partialRel A R I J) 0 K ⟨{x}, isCompact_singleton⟩ hsx).hom z) := by
    have e : (VA.transitionWeight A.lab R hU J J' • (VA.relTransfer A R I J a b c).app K) ≫
          (VA.partialRel A R I' J').res K ⟨{x}, isCompact_singleton⟩ hsx =
        (VA.partialRel A R I J).res K ⟨{x}, isCompact_singleton⟩ hsx ≫
          (VA.transitionWeight A.lab R hU J J' •
            (VA.relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) := by
      rw [Linear.smul_comp, Linear.comp_smul]
      exact congrArg (VA.transitionWeight A.lab R hU J J' • ·)
        ((VA.relTransfer A R I J a b c).naturality K ⟨{x}, isCompact_singleton⟩ hsx).symm
    have := congrArg (fun f => HomologicalComplex.homologyMap f 0) e
    simp only [HomologicalComplex.homologyMap_comp] at this
    exact ConcreteCategory.congr_hom this z
  have h1 := hval I' J' b K
    ((HomologicalComplex.homologyMap
      (VA.transitionWeight A.lab R hU J J' • (VA.relTransfer A R I J a b c).app K) 0).hom z) x hx
  have h2 := hval I J hIJ K z x hx
  have h3 := ConcreteCategory.congr_hom
    (HA.aroundRes_stalkMap (VA.coeffInclusion O hsub) hsx)
    ((VA.zerothMap (loc I J hIJ) K).hom z)
  refine h1.trans ?_
  rw [hnat, hcompat I J I' J' a b c hIJ hsub x]
  refine (congrArg _ h2.symm).trans ?_
  exact h3

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel
