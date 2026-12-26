import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

/-!
# The degree zero stalk of `partialRel I J` (Pardon Lemmas 4.3.1–4.3.2 and Prop. 4.3.3)

Off the footprint of `I, J` and on the atlas boundary both sides vanish.  At the other points the
weighted transfer to `(I, I)` is bijective (`Off`), the diagonal isomorphism is `Diag`, and the
stalks of the two vanishing sheaves agree because the vanishing set is closed.  Continuity follows
from the diagonal continuity, and the compatibility with weighted transfers from `Coh`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-! ## Stalks of the sheaves of sections vanishing on a set -/

section Vanishing

variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : GA.OrientationSystem X R)

theorem around_coeffInclusion_germ {B B' : Set X} (h : B' ⊆ B) (V : Opens X) (x : X)
    (hx : x ∈ V) (b : (vanishingOpen O B).obj V) :
    (HA.aroundStalkMap (coeffInclusion O h) {x}).hom
        ((HA.openGerm (vanishingOpen O B) V x hx).hom b) =
      (HA.openGerm (vanishingOpen O B') V x hx).hom
        (((coeffInclusion O h).app (op V)).hom b) :=
  ConcreteCategory.congr_hom
    (HA.aroundStalkMap_ι (coeffInclusion O h) {x} (op ⟨V, Set.singleton_subset_iff.mpr hx⟩)) b

theorem around_incl_coeffInclusion [T2Space X] {B B' : Set X} (h : B' ⊆ B) (x : X)
    (v : HA.openStalk (vanishingOpen O B) x) :
    (HA.aroundStalkMap (vanishingIncl O B') {x}).hom
        ((HA.aroundStalkMap (coeffInclusion O h) {x}).hom v) =
      (HA.aroundStalkMap (vanishingIncl O B) {x}).hom v := by
  obtain ⟨V, hx, b, rfl⟩ := germ_surj (vanishingOpen O B) x v
  rw [around_coeffInclusion_germ, DiagCont.around_vanishing_germ,
    DiagCont.around_vanishing_germ]
  rfl

theorem around_coeffInclusion_bijective [T2Space X] {B B' : Set X} (h : B' ⊆ B)
    (hB : IsClosed B) (x : X) (hx : x ∉ B) :
    Function.Bijective (HA.aroundStalkMap (coeffInclusion O h) {x}).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    apply DiagCont.around_vanishing_injective O B x
    rw [map_zero, ← around_incl_coeffInclusion O h x v, hv, map_zero]
  · intro w
    obtain ⟨V, hxV, b, rfl⟩ := germ_surj (vanishingOpen O B') x w
    let W : Opens X := V ⊓ ⟨Bᶜ, hB.isOpen_compl⟩
    have hxW : x ∈ W := ⟨hxV, hx⟩
    have hWV : W ≤ V := inf_le_left
    have hb : (O.openModule.res V W hWV).hom b.val ∈ vanishingSubmodule O B W :=
      fun y hy hyB => absurd hyB hy.2
    refine ⟨(HA.openGerm (vanishingOpen O B) W x hxW).hom ⟨_, hb⟩, ?_⟩
    rw [around_coeffInclusion_germ]
    have e : ((coeffInclusion O h).app (op W)).hom ⟨_, hb⟩ =
        ((vanishingOpen O B').res V W hWV).hom b := Subtype.ext rfl
    rw [e]
    exact HA.openGerm_res (vanishingOpen O B') hWV x hxW b

end Vanishing

theorem homologyMap_comp_eq {R : Type} [CommRing R] {K L M : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (g : L ⟶ M) (k : K ⟶ M) (e : f ≫ g = k) (n : ℤ) (z : K.homology n) :
    (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom z) =
      (HomologicalComplex.homologyMap k n).hom z := by
  rw [← e, HomologicalComplex.homologyMap_comp]
  rfl

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (O : ImplicitAtlas.Full.GA.OrientationSystem X R),
      ImplicitAtlas.Full.GA.LocallyOrientable A → ImplicitAtlas.Full.GA.IsOrientation A R O →
      ∃ θ : ∀ I J : Finset ι, I ⊆ J → ∀ x : X,
          ((ImplicitAtlas.Full.VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            ImplicitAtlas.Full.HA.openStalk (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)) x,
        (∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : ImplicitAtlas.KSet X)
            (s : ((ImplicitAtlas.Full.VA.partialRel A R I J).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : TopologicalSpace.Opens X) (_ : x0 ∈ V)
            (a : (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ I J hIJ y ((ImplicitAtlas.Full.HA.resH (ImplicitAtlas.Full.VA.partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (ImplicitAtlas.Full.HA.openGerm (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)) V y hy).hom a) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : ImplicitAtlas.Full.VA.outsideFoot A I' J' ∪ A.boundary ⊆
            ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)
          (x : X) (z : ((ImplicitAtlas.Full.VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0),
          θ I' J' b x
              ((HomologicalComplex.homologyMap
                (ImplicitAtlas.Full.VA.transitionWeight A.lab R h J J' •
                  (ImplicitAtlas.Full.VA.relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom z) =
            (ImplicitAtlas.Full.HA.aroundStalkMap (ImplicitAtlas.Full.VA.coeffInclusion O hsub) {x}).hom
              (θ I J hIJ x z)) := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo hO
  classical
  obtain ⟨e, he⟩ := hO
  have u : GA.NormalProductLaws A R := normalProductLaws ι X d A R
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
  refine ⟨θ, ?_, ?_⟩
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

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
