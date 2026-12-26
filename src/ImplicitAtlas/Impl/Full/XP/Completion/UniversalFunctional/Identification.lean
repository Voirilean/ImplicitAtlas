import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.HA.PureStalkGluing.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict

/-!
# Pardon, Proposition 4.3.3 and Theorem 4.3.4 on finite subatlases

The relative orientation identification of a finite atlas with a given compatible chart
identification: the diagonal stalk isomorphisms are transported to all pairs, glued on the
partial complexes and then on the homotopy colimit (Lemma A.8.2); uniqueness is local.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- The diagonal stalk isomorphisms and their transport to all pairs `I ⊆ J`, for a given
compatible identification. -/
theorem stalk_data (A : GA.Atlas X ι d) (R : Type) [CommRing R] (hU : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e) :
    ∃ θd : ∀ (I : Finset ι) (x : X),
        ((partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) x,
      (∀ (I : Finset ι) (x : X),
          ∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
              (hy : y.val ∉ A.charts.bd I)
              (hN : (chainIndex (chainShift A)).f
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
              (c : (sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
              (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
              (HomologicalComplex.homologyMap
                  (evalChains A.lab Finset.univ _ (sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                      (obsCross A R u I w v) ≫
                    toPoint (sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                      (slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
                  (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
                HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
                  (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                  ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                    (e I x y p
                      ((HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
                        (θd I x
                          (((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                              (chainIndex (chainShift A)) hN).inv.hom
                            ((HomologicalComplex.homologyMap
                              (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) ∧
      ∃ θ : ∀ I J : Finset ι, I ⊆ J → ∀ x : X,
          ((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) x,
        (∀ (I : Finset ι) (x : X) z, θ I I (Finset.Subset.refl I) x z = θd I x z) ∧
        (∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : KSet X)
            (s : ((partialRel A R I J).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : Opens X) (_ : x0 ∈ V)
            (a : (vanishingOpen O (outsideFoot A I J ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ I J hIJ y ((HA.resH (partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (HA.openGerm (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) V y hy).hom a) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : outsideFoot A I' J' ∪ A.boundary ⊆ outsideFoot A I J ∪ A.boundary)
          (x : X) (z : ((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0),
          θ I' J' b x
              ((HomologicalComplex.homologyMap
                (transitionWeight A.lab R hU J J' •
                  (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom z) =
            (HA.aroundStalkMap (coeffInclusion O hsub) {x}).hom (θ I J hIJ x z)) := by
  classical
  have diag := fun I : Finset ι => Diag.proved X ι d A R hU O hlo u e he I
  choose θd hcont hdesc using diag
  have hsingle : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X),
      x ∈ outsideFoot A I J ∪ A.boundary →
      Subsingleton (((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0) := by
    intro I J hIJ x hx
    exact (Off.proved X ι d A R hU hlo I J hIJ x).2 hx
  have hreg : ∀ (I J : Finset ι) (x : X), x ∉ outsideFoot A I J ∪ A.boundary →
      x ∈ A.regularImage I ∩ A.regularImage J := by
    intro I J x hx
    by_contra h
    exact hx (Or.inl h)
  have hclosed : ∀ I J : Finset ι, IsClosed (outsideFoot A I J ∪ A.boundary) := by
    intro I J
    exact (((A.regularImage_open I).inter (A.regularImage_open J)).isClosed_compl).union
      A.boundary_closed
  have key : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X),
      ∃ θx : ((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) x,
        x ∉ outsideFoot A I J ∪ A.boundary → ∀ z,
          (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I J ∪ A.boundary)) {x}).hom (θx z) =
            (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
              (θd I x ((HomologicalComplex.homologyMap
                (transitionWeight A.lab R hU J I •
                  (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
                    ⟨{x}, isCompact_singleton⟩) 0).hom z)) := by
    intro I J hIJ x
    by_cases hx : x ∈ outsideFoot A I J ∪ A.boundary
    · have := hsingle I J hIJ x hx
      have := DiagVanish.stalk_subsingleton O (outsideFoot A I J ∪ A.boundary) x hx
      exact ⟨LinearEquiv.ofLinear 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _)
        (LinearMap.ext fun _ => Subsingleton.elim _ _), fun h => absurd hx h⟩
    · have hbij := (Off.proved X ι d A R hU hlo I J hIJ x).1 (hreg I J x hx)
      have hsub : outsideFoot A I I ∪ A.boundary ⊆ outsideFoot A I J ∪ A.boundary := by
        rintro y (hy | hy)
        · exact Or.inl fun h => hy ⟨h.1, h.1⟩
        · exact Or.inr hy
      let σ := LinearEquiv.ofBijective _
        (around_coeffInclusion_bijective O hsub (hclosed I J) x hx)
      let φ := LinearEquiv.ofBijective _ hbij
      refine ⟨(φ.trans (θd I x)).trans σ.symm, fun _ z => ?_⟩
      have hσ : (HA.aroundStalkMap (coeffInclusion O hsub) {x}).hom
          ((φ.trans (θd I x)).trans σ.symm z) = θd I x (φ z) :=
        σ.apply_symm_apply (θd I x (φ z))
      have h2 := around_incl_coeffInclusion O hsub x ((φ.trans (θd I x)).trans σ.symm z)
      rw [hσ] at h2
      exact h2.symm
  choose θ hθ using key
  have hdiag : ∀ (I : Finset ι) (x : X) z, θ I I (Finset.Subset.refl I) x z = θd I x z := by
    intro I x z
    by_cases hx : x ∈ outsideFoot A I I ∪ A.boundary
    · have := hsingle I I (Finset.Subset.refl I) x hx
      rw [Subsingleton.elim z 0]
      simp only [map_zero]
    · apply DiagCont.around_vanishing_injective O (outsideFoot A I I ∪ A.boundary) x
      rw [hθ I I (Finset.Subset.refl I) x hx]
      have e : relTransfer A R I I (Finset.Subset.refl I) (Finset.Subset.refl I)
          (Finset.Subset.refl I) = HA.KArrow.id (partialRel A R I I) :=
        relTransfer_id A R I I (Finset.Subset.refl I)
      have e' : (transitionWeight A.lab R hU I I •
          (relTransfer A R I I (Finset.Subset.refl I) (Finset.Subset.refl I)
            (Finset.Subset.refl I)).app ⟨{x}, isCompact_singleton⟩) =
          𝟙 ((partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩) := by
        rw [transitionWeight_self, one_smul, e]
        rfl
      rw [e', HomologicalComplex.homologyMap_id]
      rfl
  refine ⟨θd, fun I x => hdesc I x, θ, hdiag, ?_, ?_⟩
  · intro I J hIJ K s x0 hx0
    have hnat : ∀ (L : KSet X) (hL : L.1 ⊆ K.1),
        (transitionWeight A.lab R hU J I •
            (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app K) ≫
            (partialRel A R I I).res K L hL =
          (partialRel A R I J).res K L hL ≫
            (transitionWeight A.lab R hU J I •
              (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app L) := by
      intro L hL
      rw [Linear.smul_comp, Linear.comp_smul]
      exact congrArg (transitionWeight A.lab R hU J I • ·)
        ((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).naturality
          K L hL).symm
    set s' := (HomologicalComplex.homologyMap
      (transitionWeight A.lab R hU J I •
        (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app K) 0).hom s
      with hs'
    have nat : ∀ (y : X) (hyK : y ∈ K.1),
        (HA.resH (partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hyK)).hom s' =
          (HomologicalComplex.homologyMap
            (transitionWeight A.lab R hU J I •
              (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
                ⟨{y}, isCompact_singleton⟩) 0).hom
            ((HA.resH (partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hyK)).hom s) := by
      intro y hyK
      have := congrArg (fun f => HomologicalComplex.homologyMap f 0)
        (hnat ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hyK))
      simp only [HomologicalComplex.homologyMap_comp] at this
      exact ConcreteCategory.congr_hom this s
    obtain ⟨V, hxV, a, ha⟩ := hcont I K s' x0 hx0
    by_cases hx0B : x0 ∈ outsideFoot A I J ∪ A.boundary
    · have h0 : (HA.resH (partialRel A R I I) 0 K ⟨{x0}, isCompact_singleton⟩
          (Set.singleton_subset_iff.2 hx0)).hom s' = 0 := by
        have := hsingle I J hIJ x0 hx0B
        rw [nat x0 hx0, Subsingleton.elim ((HA.resH (partialRel A R I J) 0 K
          ⟨{x0}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx0)).hom s) 0, map_zero]
      have hg : (HA.openGerm (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) V x0 hxV).hom a
          = 0 := by
        rw [← ha x0 hx0 hxV, h0, map_zero]
      obtain ⟨W, hxW, hWV, hres⟩ :=
        (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff
          (F := vanishingOpen O (outsideFoot A I I ∪ A.boundary)) V x0 hxV a).1 hg
      refine ⟨W, hxW, 0, fun y hyK hy => ?_⟩
      rw [map_zero]
      have h1 : (HA.resH (partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
          (Set.singleton_subset_iff.2 hyK)).hom s' = 0 := by
        apply (θd I y).injective
        rw [map_zero, ha y hyK (hWV hy)]
        have := HA.openGerm_res (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) hWV y hy a
        rw [hres, map_zero] at this
        exact this.symm
      have h2 : (HA.resH (partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
          (Set.singleton_subset_iff.2 hyK)).hom s = 0 := by
        by_cases hyB : y ∈ outsideFoot A I J ∪ A.boundary
        · have := hsingle I J hIJ y hyB
          exact Subsingleton.elim _ _
        · have hbij := (Off.proved X ι d A R hU hlo I J hIJ y).1 (hreg I J y hyB)
          refine hbij.1 ?_
          rw [map_zero, ← nat y hyK]
          exact h1
      rw [h2, map_zero]
    · let W : Opens X := V ⊓ ⟨(outsideFoot A I J ∪ A.boundary)ᶜ, (hclosed I J).isOpen_compl⟩
      have hWV : W ≤ V := inf_le_left
      have hb : (O.openModule.res V W hWV).hom a.val ∈
          vanishingSubmodule O (outsideFoot A I J ∪ A.boundary) W :=
        fun y hy hyB => absurd hyB hy.2
      refine ⟨W, ⟨hxV, hx0B⟩, ⟨_, hb⟩, fun y hyK hy => ?_⟩
      apply DiagCont.around_vanishing_injective O (outsideFoot A I J ∪ A.boundary) y
      rw [hθ I J hIJ y hy.2, ← nat y hyK, ha y hyK hy.1, DiagCont.around_vanishing_germ,
        DiagCont.around_vanishing_germ]
      exact (HA.openGerm_res O.openModule hWV y hy a.val).symm
  · intro I J I' J' a b c hIJ hsub x z
    by_cases hx : x ∈ outsideFoot A I J ∪ A.boundary
    · have := hsingle I J hIJ x hx
      rw [Subsingleton.elim z 0]
      simp only [map_zero]
    have hx' : x ∉ outsideFoot A I' J' ∪ A.boundary := fun h => hx (hsub h)
    have r1 := hreg I J x hx
    have r2 := hreg I' J' x hx'
    apply DiagCont.around_vanishing_injective O (outsideFoot A I' J' ∪ A.boundary) x
    rw [hθ I' J' b x hx', around_incl_coeffInclusion, hθ I J hIJ x hx]
    have hI'J : I' ⊆ J := b.trans c
    set z' := (HomologicalComplex.homologyMap
      (transitionWeight A.lab R hU J I' •
        (relTransfer A R I J (Finset.Subset.refl I) a hI'J).app
          ⟨{x}, isCompact_singleton⟩) 0).hom z with hz'
    have eA : (HomologicalComplex.homologyMap
          (transitionWeight A.lab R hU J' I' •
            (relTransfer A R I' J' (Finset.Subset.refl I') (Finset.Subset.refl I') b).app
              ⟨{x}, isCompact_singleton⟩) 0).hom
          ((HomologicalComplex.homologyMap
            (transitionWeight A.lab R hU J J' •
              (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom z) =
        (HomologicalComplex.homologyMap
          (transitionWeight A.lab R hU I' I' •
            (relTransfer A R I I' a (Finset.Subset.refl I') (Finset.Subset.refl I')).app
              ⟨{x}, isCompact_singleton⟩) 0).hom z' := by
      have c1 := congrArg (fun f => f.app ⟨{x}, isCompact_singleton⟩)
        (relTransfer_comp A R I J a b c (Finset.Subset.refl I') (Finset.Subset.refl I') b)
      have c2 := congrArg (fun f => f.app ⟨{x}, isCompact_singleton⟩)
        (relTransfer_comp A R I J (Finset.Subset.refl I) a hI'J a (Finset.Subset.refl I')
          (Finset.Subset.refl I'))
      have k1 : (transitionWeight A.lab R hU J J' •
              (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) ≫
            (transitionWeight A.lab R hU J' I' •
              (relTransfer A R I' J' (Finset.Subset.refl I') (Finset.Subset.refl I') b).app
                ⟨{x}, isCompact_singleton⟩) =
          transitionWeight A.lab R hU J I' •
            (relTransfer A R I J (a.trans (Finset.Subset.refl I')) (Finset.Subset.refl I')
              (b.trans c)).app ⟨{x}, isCompact_singleton⟩ := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, transitionWeight_comp A.lab R hU I' J' J b c]
        exact congrArg _ c1
      have k2 : (transitionWeight A.lab R hU J I' •
              (relTransfer A R I J (Finset.Subset.refl I) a hI'J).app
                ⟨{x}, isCompact_singleton⟩) ≫
            (transitionWeight A.lab R hU I' I' •
              (relTransfer A R I I' a (Finset.Subset.refl I') (Finset.Subset.refl I')).app
                ⟨{x}, isCompact_singleton⟩) =
          transitionWeight A.lab R hU J I' •
            (relTransfer A R I J (a.trans (Finset.Subset.refl I')) (Finset.Subset.refl I')
              (b.trans c)).app ⟨{x}, isCompact_singleton⟩ := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, transitionWeight_self, mul_one]
        exact congrArg _ c2
      exact (homologyMap_comp_eq _ _ _ k1 0 z).trans (homologyMap_comp_eq _ _ _ k2 0 z).symm
    have eB : (HomologicalComplex.homologyMap
          (transitionWeight A.lab R hU J I •
            (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
              ⟨{x}, isCompact_singleton⟩) 0).hom z =
        (HomologicalComplex.homologyMap
          (transitionWeight A.lab R hU I' I •
            (relTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) a).app
              ⟨{x}, isCompact_singleton⟩) 0).hom z' := by
      have c3 := congrArg (fun f => f.app ⟨{x}, isCompact_singleton⟩)
        (relTransfer_comp A R I J (Finset.Subset.refl I) a hI'J (Finset.Subset.refl I)
          (Finset.Subset.refl I) a)
      have k3 : (transitionWeight A.lab R hU J I' •
              (relTransfer A R I J (Finset.Subset.refl I) a hI'J).app
                ⟨{x}, isCompact_singleton⟩) ≫
            (transitionWeight A.lab R hU I' I •
              (relTransfer A R I I' (Finset.Subset.refl I) (Finset.Subset.refl I) a).app
                ⟨{x}, isCompact_singleton⟩) =
          transitionWeight A.lab R hU J I •
            (relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
              ⟨{x}, isCompact_singleton⟩ := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, transitionWeight_comp A.lab R hU I I' J a hI'J]
        exact congrArg _ c3
      exact (homologyMap_comp_eq _ _ _ k3 0 z).symm
    rw [eA, eB]
    exact Coh.proved X ι d A R hU O hlo u e he I I' a x ⟨r1.1, r2.1⟩ (θd I x) (θd I' x)
      (fun y p hy hN c w v => hdesc I x y p hy hN c w v)
      (fun y p hy hN c w v => hdesc I' x y p hy hN c w v) z'


/-- The degree zero identifications of the relative partial complexes. -/
theorem loc_data (A : GA.Atlas X ι d) (R : Type) [CommRing R] (hU : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A)
    (θ : ∀ I J : Finset ι, I ⊆ J → ∀ x : X,
          ((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) x)
    (hcont : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : KSet X)
            (s : ((partialRel A R I J).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : Opens X) (_ : x0 ∈ V)
            (a : (vanishingOpen O (outsideFoot A I J ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ I J hIJ y ((HA.resH (partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (HA.openGerm (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) V y hy).hom a)
    (hcompat : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : outsideFoot A I' J' ∪ A.boundary ⊆ outsideFoot A I J ∪ A.boundary)
          (x : X) (z : ((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0),
          θ I' J' b x
              ((HomologicalComplex.homologyMap
                (transitionWeight A.lab R hU J J' •
                  (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom z) =
            (HA.aroundStalkMap (coeffInclusion O hsub) {x}).hom (θ I J hIJ x z)) :
    ∃ loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialRel A R I J))
        (orientationComplex O (outsideFoot A I J ∪ A.boundary)),
      (∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ)) ∧
      (∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : KSet X) (s : ((partialRel A R I J).obj K).homology 0)
          (x : X) (hx : x ∈ K.1),
        (show HA.openStalk (vanishingOpen O (outsideFoot A I J ∪ A.boundary)) x from
          ((HA.alphaToCompact (vanishingOpen O (outsideFoot A I J ∪ A.boundary))).res K
            ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx)).hom
              ((zerothMap (loc I J hIJ) K).hom s)) =
          θ I J hIJ x ((HA.resH (partialRel A R I J) 0 K ⟨{x}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx)).hom s)) ∧
      (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
        (hsub : outsideFoot A I' J' ∪ A.boundary ⊆ outsideFoot A I J ∪ A.boundary)
        (K : KSet X) (z : ((partialRel A R I J).obj K).homology 0),
        zerothMap (loc I' J' b) K
            (HomologicalComplex.homologyMap
              (transitionWeight A.lab R hU J J' • (relTransfer A R I J a b c).app K) 0 z) =
          (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
            (zerothMap (loc I J hIJ) K z)) := by
  classical
  have glue := fun (I J : Finset ι) (hIJ : I ⊆ J) =>
    ImplicitAtlas.Impl.Full.HA.PureStalkGluing.proved R X (partialRel A R I J)
      (vanishingOpen O (outsideFoot A I J ∪ A.boundary))
      (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I J hIJ).1
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.vanishingOpen_sheaf O _) (θ I J hIJ) (hcont I J hIJ)
  choose loc hz hval hsep using glue
  refine ⟨loc, hz, hval, ?_⟩
  intro I J I' J' a b c hIJ hsub K z
  apply hsep I' J' b K
  intro x hx
  have hsx : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
  have hnat : (HA.resH (partialRel A R I' J') 0 K ⟨{x}, isCompact_singleton⟩ hsx).hom
        ((HomologicalComplex.homologyMap
          (transitionWeight A.lab R hU J J' • (relTransfer A R I J a b c).app K) 0).hom z) =
      (HomologicalComplex.homologyMap
        (transitionWeight A.lab R hU J J' •
          (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom
        ((HA.resH (partialRel A R I J) 0 K ⟨{x}, isCompact_singleton⟩ hsx).hom z) := by
    have e : (transitionWeight A.lab R hU J J' • (relTransfer A R I J a b c).app K) ≫
          (partialRel A R I' J').res K ⟨{x}, isCompact_singleton⟩ hsx =
        (partialRel A R I J).res K ⟨{x}, isCompact_singleton⟩ hsx ≫
          (transitionWeight A.lab R hU J J' •
            (relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) := by
      rw [Linear.smul_comp, Linear.comp_smul]
      exact congrArg (transitionWeight A.lab R hU J J' • ·)
        ((relTransfer A R I J a b c).naturality K ⟨{x}, isCompact_singleton⟩ hsx).symm
    have := congrArg (fun f => HomologicalComplex.homologyMap f 0) e
    simp only [HomologicalComplex.homologyMap_comp] at this
    exact ConcreteCategory.congr_hom this z
  have h1 := hval I' J' b K
    ((HomologicalComplex.homologyMap
      (transitionWeight A.lab R hU J J' • (relTransfer A R I J a b c).app K) 0).hom z) x hx
  have h2 := hval I J hIJ K z x hx
  have h3 := ConcreteCategory.congr_hom
    (HA.aroundRes_stalkMap (coeffInclusion O hsub) hsx)
    ((zerothMap (loc I J hIJ) K).hom z)
  refine h1.trans ?_
  rw [hnat, hcompat I J I' J' a b c hIJ hsub x]
  refine (congrArg _ h2.symm).trans ?_
  exact h3


/-! ## The identification of the virtual cochains -/

/-- The compatible system of isomorphisms of Lemma A.8.2 given by the local identifications. -/
def relGluing (B : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
    (O : GA.OrientationSystem X R) (hUc : HA.gluingCover B.regularImage)
    (loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialRel B R I J))
        (orientationComplex O (outsideFoot B I J ∪ B.boundary)))
    (hzr : ∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ))
    (hcr : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
        (hsub : outsideFoot B I' J' ∪ B.boundary ⊆ outsideFoot B I J ∪ B.boundary)
        (K : KSet X) (z : ((partialRel B R I J).obj K).homology 0),
        zerothMap (loc I' J' b) K
            (HomologicalComplex.homologyMap
              (transitionWeight B.lab R h J J' • (relTransfer B R I J a b c).app K) 0 z) =
          (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
            (zerothMap (loc I J hIJ) K z))
    (hS : ∀ I J x, x ∈ outsideFoot B I J ∪ B.boundary ↔
      x ∈ B.boundary ∨ x ∉ B.regularImage I ∩ B.regularImage J) :
    HA.GluingIsos (vanishingOpen O B.boundary) B.regularImage hUc
      (AbsoluteRelative.relK B R h) :=
  { iso := fun I J hIJ => AbsoluteRelative.alphaIso
      (AbsoluteRelative.pieceIso O B.boundary (outsideFoot B I J ∪ B.boundary) B.regularImage
        I J (hS I J)) ≪≫ (AbsoluteRelative.zerothIso (loc I J hIJ) (hzr I J hIJ)).symm
    compat := by
      intro I J I' J' a b c
      have hsub : outsideFoot B I' J' ∪ B.boundary ⊆ outsideFoot B I J ∪ B.boundary :=
        fun x hx => (hS I J x).2
          (((hS I' J' x).1 hx).imp_right
            (fun hn hm => hn (hUc.piece_subset a b c hm)))
      have hpm : HA.gluingPieceMap (vanishingOpen O B.boundary) B.regularImage hUc a b c ≫
            (AbsoluteRelative.pieceIso O B.boundary (outsideFoot B I' J' ∪ B.boundary)
              B.regularImage I' J' (hS I' J')).hom =
          (AbsoluteRelative.pieceIso O B.boundary (outsideFoot B I J ∪ B.boundary)
              B.regularImage I J (hS I J)).hom ≫ coeffInclusion O hsub := by
        apply NatTrans.ext
        funext V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact Subtype.ext rfl
      have hz : (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c)))
              (hzr I J _)).hom ≫ HA.alphaToCompactMap (coeffInclusion O hsub) =
          HA.homologyModuleMap ((AbsoluteRelative.relK B R h).map (a.trans (b.trans c)) b a c) 0 ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).hom := by
        apply NatTrans.ext
        funext K
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact (hcr I J I' J' a b c (a.trans (b.trans c)) hsub K.unop z).symm
      have hz' : HA.alphaToCompactMap (coeffInclusion O hsub) ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).inv =
          (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c))) (hzr I J _)).inv ≫
            HA.homologyModuleMap
              ((AbsoluteRelative.relK B R h).map (a.trans (b.trans c)) b a c) 0 := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hz
      change HA.alphaToCompactMap
            (HA.gluingPieceMap (vanishingOpen O B.boundary) B.regularImage hUc a b c) ≫
          (HA.alphaToCompactMap (AbsoluteRelative.pieceIso O B.boundary
              (outsideFoot B I' J' ∪ B.boundary) B.regularImage I' J' (hS I' J')).hom ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).inv) =
        (HA.alphaToCompactMap (AbsoluteRelative.pieceIso O B.boundary
              (outsideFoot B I J ∪ B.boundary) B.regularImage I J (hS I J)).hom ≫
            (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c))) (hzr I J _)).inv) ≫
          HA.homologyModuleMap ((AbsoluteRelative.relK B R h).map (a.trans (b.trans c)) b a c) 0
      rw [← Category.assoc, ← HA.alphaToCompactMap_comp, hpm, HA.alphaToCompactMap_comp,
        Category.assoc, Category.assoc, hz'] }

/-- Theorem 4.3.4 for a finite atlas with a given compatible chart identification. -/
theorem atlas_identification (B : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt B.lab R) (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable B)
    (u : GA.NormalProductLaws B R) (e : GA.OrientationIdentification B R O)
    (he : GA.CompatibleIdentification B R O e) :
    (∃! j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary),
        IsRelativeOrientationIdentification B R h O u e j) ∧
      ∀ j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary),
        IsRelativeOrientationIdentification B R h O u e j →
        ∃! c : ((virtualRel B R h).obj (fullSupport X)).homology d ≃ₗ[R]
            HA.compactCechH (orientationComplex O B.boundary) d,
          comparisonSquare (virtualRel B R h) (orientationComplex O B.boundary) j d c := by
  classical
  obtain ⟨θd, hdesc, θ, hdiag, hcont, hcompat⟩ := stalk_data B R h O hlo u e he
  obtain ⟨loc, hzr, hval, hcr⟩ := loc_data B R h O hlo θ hcont hcompat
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
  obtain ⟨hpure, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O B.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O B.boundary) (AbsoluteRelative.relK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  let ψ := inv φ
  have hψφ : ∀ (K : (KSet X)ᵒᵖ) x, (φ.app K).hom ((ψ.app K).hom x) = x := fun K x =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.app K) (IsIso.inv_hom_id φ)) x
  have hφψ : ∀ (K : (KSet X)ᵒᵖ) y, (ψ.app K).hom ((φ.app K).hom y) = y := fun K y =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.app K) (IsIso.hom_inv_id φ)) y
  let j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary) :=
    HA.CompactCech.moduleKArrow ψ
  have hzj : ∀ K : KSet X, zerothMap j K = ψ.app (op K) := by
    intro K
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ.app (op K))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom = _
    rw [HomologicalComplex.single_map_f_self]
    simp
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
  have hψvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialRel B R I I).obj K).homology 0),
      (ψ.app (op K)).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom z) =
        ((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
          ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z) := fun I K z => by
    rw [← hvertex I K z]
    exact hφψ _ _
  have hres1 : ∀ (I : Finset ι) (y : X) (z : ((partialRel B R I I).obj
        ⟨{y}, isCompact_singleton⟩).homology 0),
      (HA.resH (partialRel B R I I) 0 ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩
        (Set.Subset.refl _)).hom z = z := by
    intro I y z
    unfold HA.resH
    rw [(partialRel B R I I).res_id, HomologicalComplex.homologyMap_id]
    rfl
  have hloc_pt : ∀ (I : Finset ι) (y : X) (z : ((partialRel B R I I).obj
        ⟨{y}, isCompact_singleton⟩).homology 0),
      (show HA.openStalk (vanishingOpen O (outsideFoot B I I ∪ B.boundary)) y from
        (zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩).hom z) =
        θd I y z := by
    intro I y z
    have h1 := hval I I (Finset.Subset.refl I) ⟨{y}, isCompact_singleton⟩ z y rfl
    rw [hdiag, hres1] at h1
    rw [← h1]
    have r1 : (HA.alphaToCompact (vanishingOpen O (outsideFoot B I I ∪ B.boundary))).res
        ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _) = 𝟙 _ :=
      (HA.alphaToCompact (vanishingOpen O (outsideFoot B I I ∪ B.boundary))).res_id _
    rw [r1]
    rfl
  have hvalue : ∀ (I : Finset ι) (K : KSet X) (x : X) (hx : x ∈ K.1)
      (z : ((partialRel B R I I).obj K).homology 0),
      (valueAt O B.boundary K x hx).hom ((zerothMap j K).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0).hom z)) =
        (HA.aroundStalkMap (vanishingIncl O (outsideFoot B I I ∪ B.boundary)) {x}).hom
          (θd I x ((HA.resH (partialRel B R I I) 0 K ⟨{x}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx)).hom z)) := by
    intro I K x hx z
    have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
    rw [hzj]
    refine (congrArg (valueAt O B.boundary K x hx).hom (hψvertex I K z)).trans ?_
    have h1 := hval I I (Finset.Subset.refl I) K z x hx
    rw [hdiag] at h1
    have h2 := ConcreteCategory.congr_hom
      (HA.aroundRes_stalkMap (coeffInclusion O (hsub I)) hxK)
      ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)
    have h2' : ((HA.alphaToCompact (vanishingOpen O B.boundary)).res K
          ⟨{x}, isCompact_singleton⟩ hxK).hom
          (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
        (HA.aroundStalkMap (coeffInclusion O (hsub I)) {x}).hom
          (((HA.alphaToCompact (vanishingOpen O (outsideFoot B I I ∪ B.boundary))).res K
            ⟨{x}, isCompact_singleton⟩ hxK).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) := by
      first | exact h2 | exact h2.symm
    refine Eq.trans (congrArg (HA.aroundStalkMap (vanishingIncl O B.boundary) {x}).hom h2') ?_
    refine (around_incl_coeffInclusion O (hsub I) x _).trans ?_
    exact congrArg _ h1
  have hpred : IsRelativeOrientationIdentification B R h O u e j := by
    refine ⟨fun K => ?_, fun I K x hx y p hy hN c w v => ?_⟩
    · rw [hzj]
      exact ConcreteCategory.bijective_of_isIso (ψ.app (op K))
    · have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
      have hval' := hvalue I K x hx
        (((twistedChains B R I I K).extendHomologyIso (chainIndex (chainShift B)) hN).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap B R I K) _).hom c))
      have hrep := DiagCont.rep_restrict B R I K ⟨{x}, isCompact_singleton⟩ hxK _ hN c _ rfl
      have hpt := DiagCont.point_restrict B R I K ⟨{x}, isCompact_singleton⟩ hxK _
        (obsCross B R u I w v) (y, 0) (slice_point_mem B I K x hx y p)
        (slice_point_mem B I ⟨{x}, isCompact_singleton⟩ x rfl y p) c
      have hd := hdesc I x y p hy hN
        ((HomologicalComplex.homologyMap
          (DiagCont.sliceRestrict B R I K ⟨{x}, isCompact_singleton⟩ hxK) _).hom c) w v
      rw [hrep, ← hval', hpt] at hd
      refine Eq.trans ?_ hd
      rw [HomologicalComplex.homologyMap_comp]
      rfl
  have hpoint : ∀ j' : HA.KArrow (HA.degreeZero (virtualRel B R h))
        (orientationComplex O B.boundary), IsRelativeOrientationIdentification B R h O u e j' →
      ∀ (y : X) (z : ((virtualRel B R h).obj ⟨{y}, isCompact_singleton⟩).homology 0),
        (zerothMap j' ⟨{y}, isCompact_singleton⟩).hom z =
          (zerothMap j ⟨{y}, isCompact_singleton⟩).hom z := by
    intro j' hj' y z
    by_cases hyb : y ∈ B.boundary
    · have := DiagVanish.stalk_subsingleton O B.boundary y hyb
      exact Subsingleton.elim (α := HA.openStalk (vanishingOpen O B.boundary) y) _ _
    obtain ⟨I, hyI⟩ := hUc.cover y
    have hyS : y ∉ outsideFoot B I I ∪ B.boundary := fun hm =>
      ((hS I I y).1 hm).elim hyb (fun h' => h' ⟨hyI, hyI⟩)
    have hco := around_coeffInclusion_bijective O (hsub I) (hclosed I) y hyS
    let Hv := HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram B R h ⟨{y}, isCompact_singleton⟩) I) 0
    have hHv : ∀ z', Hv.hom z' = (φ.app (op ⟨{y}, isCompact_singleton⟩)).hom
        ((HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom
          ((zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩).hom z')) :=
      fun z' => (hvertex I ⟨{y}, isCompact_singleton⟩ z').symm
    have hHbij : Function.Bijective Hv.hom := by
      have e1 : ⇑Hv.hom = (fun a => (φ.app (op ⟨{y}, isCompact_singleton⟩)).hom a) ∘
          (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom ∘
          (zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩).hom :=
        funext hHv
      rw [e1]
      exact (ConcreteCategory.bijective_of_isIso (φ.app (op ⟨{y}, isCompact_singleton⟩))).comp
        (hco.comp (hzr I I _ _))
    obtain ⟨z', hz'⟩ := hHbij.2 z
    rw [← hz']
    let σ := LinearEquiv.ofBijective
      (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom hco
    let θ' : ((partialRel B R I I).obj ⟨{y}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
        HA.openStalk (vanishingOpen O (outsideFoot B I I ∪ B.boundary)) y :=
      (LinearEquiv.ofBijective Hv.hom hHbij).trans
        ((LinearEquiv.ofBijective (zerothMap j' ⟨{y}, isCompact_singleton⟩).hom (hj'.1 _)).trans
          σ.symm)
    have hσθ : ∀ m, (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom (θ' m) =
        (zerothMap j' ⟨{y}, isCompact_singleton⟩).hom (Hv.hom m) := fun m =>
      σ.apply_symm_apply _
    have hθval : ∀ m, (HA.aroundStalkMap (vanishingIncl O (outsideFoot B I I ∪ B.boundary))
          {y}).hom (θ' m) =
        (valueAt O B.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom
          ((zerothMap j' ⟨{y}, isCompact_singleton⟩).hom (Hv.hom m)) := by
      intro m
      have r1 : (HA.alphaToCompact (vanishingOpen O B.boundary)).res
          ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _) = 𝟙 _ :=
        (HA.alphaToCompact (vanishingOpen O B.boundary)).res_id _
      refine (around_incl_coeffInclusion O (hsub I) y (θ' m)).symm.trans ?_
      rw [hσθ]
      change _ = (HA.aroundStalkMap (vanishingIncl O B.boundary) {y}).hom
        (((HA.alphaToCompact (vanishingOpen O B.boundary)).res
          ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _)).hom _)
      rw [r1]
      rfl
    have heq : θ' z' = θd I y z' := by
      obtain ⟨m, hm⟩ := ((ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d B R
        h hlo I I (Finset.Subset.refl I) y).1 ⟨hyI, hyI⟩).2 z'
      apply DiagCont.around_vanishing_injective O (outsideFoot B I I ∪ B.boundary) y
      rw [← hm]
      refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.proved X ι d B R h O hlo u e he
        I I (Finset.Subset.refl I) y ⟨hyI, hyI⟩ (θd I y) θ' (hdesc I y) ?_ m
      intro y' p hy hN c w v
      rw [hθval]
      exact hj'.2 I ⟨{y}, isCompact_singleton⟩ y rfl y' p hy hN c w v
    refine (hσθ z').symm.trans ?_
    rw [heq, hzj]
    refine Eq.trans ?_ (hψvertex I ⟨{y}, isCompact_singleton⟩ z').symm
    change (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom (θd I y z') =
      (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom
        ((zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩).hom z')
    exact congrArg _ (hloc_pt I y z').symm
  have huniq : ∀ j' : HA.KArrow (HA.degreeZero (virtualRel B R h))
        (orientationComplex O B.boundary), IsRelativeOrientationIdentification B R h O u e j' →
      j' = j := by
    intro j' hj'
    have hzero : ∀ K, zerothMap j' K = zerothMap j K := by
      intro K
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      rw [← sub_eq_zero]
      set t := (zerothMap j' K).hom s - (zerothMap j K).hom s with ht
      suffices hφt : (φ.app (op K)).hom t = 0 by
        have := congrArg (ψ.app (op K)).hom hφt
        rwa [hφψ, map_zero] at this
      apply ImplicitAtlas.Impl.Full.HA.PureStalkGluing.eq_zero_of_points
        (HA.homologyModuleK (HA.totalKDiagram (AbsoluteRelative.relK B R h)) 0)
        (ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB.compactSheaf_H0 R _ hpure) K
      intro y hy
      have hyK : ({y} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hy
      have nat : ((HA.homologyModuleK (HA.totalKDiagram (AbsoluteRelative.relK B R h)) 0).res K
            ⟨{y}, isCompact_singleton⟩ hyK).hom ((φ.app (op K)).hom t) =
          (φ.app (op ⟨{y}, isCompact_singleton⟩)).hom
            (((HA.alphaToCompact (vanishingOpen O B.boundary)).res K
              ⟨{y}, isCompact_singleton⟩ hyK).hom t) :=
        (ConcreteCategory.congr_hom (φ.naturality
          (homOfLE (show (⟨{y}, isCompact_singleton⟩ : KSet X) ≤ K from hyK)).op) t).symm
      refine nat.trans ?_
      have h0 : ((HA.alphaToCompact (vanishingOpen O B.boundary)).res K
          ⟨{y}, isCompact_singleton⟩ hyK).hom t = 0 := by
        have r : ∀ j'' : HA.KArrow (HA.degreeZero (virtualRel B R h))
              (orientationComplex O B.boundary),
            ((HA.alphaToCompact (vanishingOpen O B.boundary)).res K
              ⟨{y}, isCompact_singleton⟩ hyK).hom ((zerothMap j'' K).hom s) =
            (zerothMap j'' ⟨{y}, isCompact_singleton⟩).hom
              ((HA.resH (virtualRel B R h) 0 K ⟨{y}, isCompact_singleton⟩ hyK).hom s) :=
          fun j'' => (ConcreteCategory.congr_hom
            (AbsoluteRelative.zerothMap_res j'' K ⟨{y}, isCompact_singleton⟩ hyK) s).symm
        rw [ht, map_sub, sub_eq_zero, r j', r j]
        exact hpoint j' hj' y _
      rw [h0, map_zero]
    apply HA.KArrow.ext
    intro K
    have e0 : ∀ j'' : HA.KArrow (HA.degreeZero (virtualRel B R h))
          (orientationComplex O B.boundary),
        (j''.app K).f 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              (((virtualRel B R h).obj K).homology 0)).hom ≫
            zerothMap j'' K ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((orientationSections O B.boundary).obj K)).inv := by
      intro j''
      unfold zerothMap
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    have : (j'.app K).f 0 = (j.app K).f 0 := by
      rw [e0 j', e0 j, hzero]
    exact HomologicalComplex.from_single_hom_ext this
  refine ⟨⟨j, hpred, huniq⟩, fun j' hj' => ?_⟩
  rw [huniq j' hj']
  have hcomp : HA.comparison (virtualRel B R h) :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X _ hpure
  obtain ⟨h1, h2, h3⟩ := hcomp d
  have h4 := ImplicitAtlas.Full.EQ.coefficient_bijective_of_zerothIso
    (F := virtualRel B R h) (G := orientationSections O B.boundary) j hpred.1 d
  let a := LinearEquiv.ofBijective (HA.augment (virtualRel B R h) d) h1
  let t := LinearEquiv.ofBijective (HA.coefficient (HA.truncArrow (virtualRel B R h)) d) h2
  let z0 := LinearEquiv.ofBijective (HA.coefficient (HA.zeroArrow (virtualRel B R h)) d) h3
  let cj := LinearEquiv.ofBijective (HA.coefficient j d) h4
  refine ⟨a.trans (t.trans (z0.symm.trans cj)),
    fun z => ⟨z0.symm (t (a z)), z0.apply_symm_apply _, rfl⟩, fun c' hc' => ?_⟩
  apply LinearEquiv.ext
  intro z
  obtain ⟨w, hw1, hw2⟩ := hc' z
  have hw : w = z0.symm (t (a z)) := by
    apply h3.1
    rw [hw1]
    exact (z0.apply_symm_apply (t (a z))).symm
  rw [← hw2, hw]
  rfl

theorem identification :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
        ∀ (S : Finset ι) (hv : GA.RestrictionValid A (↑S : Set ι))
          (u : GA.NormalProductLaws (A.restrict (↑S : Set ι) hv) R),
          (∃! j : HA.KArrow (HA.degreeZero (virtualRel (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h))) (orientationComplex O A.boundary),
            IsRelativeOrientationIdentification (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h) O u
              (restrictFrames A (↑S : Set ι) hv R O e) j) ∧
          ∀ j : HA.KArrow (HA.degreeZero (virtualRel (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h))) (orientationComplex O A.boundary),
            IsRelativeOrientationIdentification (A.restrict (↑S : Set ι) hv) R
              (unitsAt_restrict A (↑S : Set ι) hv R h) O u
              (restrictFrames A (↑S : Set ι) hv R O e) j →
            ∃! c : ((virtualRel (A.restrict (↑S : Set ι) hv) R
                (unitsAt_restrict A (↑S : Set ι) hv R h)).obj (fullSupport X)).homology d ≃ₗ[R]
                HA.compactCechH (orientationComplex O A.boundary) d,
              comparisonSquare (virtualRel (A.restrict (↑S : Set ι) hv) R
                (unitsAt_restrict A (↑S : Set ι) hv R h)) (orientationComplex O A.boundary) j d c :=
  fun X _ _ _ ι _ d A R _ h O hlo e he S hv u =>
    atlas_identification (A.restrict (↑S : Set ι) hv) R (unitsAt_restrict A (↑S : Set ι) hv R h)
      O (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict hv hlo) u
      (restrictFrames A (↑S : Set ι) hv R O e)
      (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict hv O e he)

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
