import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqPoint
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqCorner
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.QI

/-!
# The orientation square of Proposition 6.2.3

The isomorphism of stalks `o_X ≅ o_{X_{≤ s}}` is the composite of the inverse of (6.2.6) followed
by the identification (4.3.2) with the projection to the strata below `s` followed by (6.2.6) for
`X_{≤ s}`, at a point; both are bijective there.  Naturality in the compactum then gives the
square on every compact set.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct DirectSum Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

theorem valueAt_zerothMap_res {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {R : Type} [CommRing R] {F : HA.KComplex R X} (O : GA.OrientationSystem X R)
    (j : HA.KArrow (HA.degreeZero F) (orientationComplex O ∅)) (K L : KSet X) (hLK : L.1 ⊆ K.1)
    (x : X) (hxK : x ∈ K.1) (hxL : x ∈ L.1) (hL : L = ⟨{x}, isCompact_singleton⟩)
    (c : (F.obj K).homology 0) :
    valueAt O ∅ K x hxK (zerothMap j K c) =
      valueAt O ∅ L x hxL (zerothMap j L (HomologicalComplex.homologyMap (F.res K L hLK) 0 c)) := by
  subst hL
  have nat : zerothMap j ⟨{x}, isCompact_singleton⟩
        (HomologicalComplex.homologyMap (F.res K ⟨{x}, isCompact_singleton⟩ hLK) 0 c) =
      (orientationSections O ∅).res K ⟨{x}, isCompact_singleton⟩ hLK (zerothMap j K c) :=
    ConcreteCategory.congr_hom
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res j K
        ⟨{x}, isCompact_singleton⟩ hLK) c
  rw [nat]
  have r1 : (orientationSections O ∅).res ⟨{x}, isCompact_singleton⟩ ⟨{x}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ := (orientationSections O ∅).res_id _
  unfold valueAt
  rw [r1, Category.id_comp]
  rfl

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

theorem gHom_res (K : KSet X) {L : KSet X} (hKL : L.1 ⊆ K.1) (t : S)
    (lam : (SA.orientData.line t).carrier ≃ₗ[ℤ] ℤ) (hA : CoboundaryAnticommute SA) :
    (stratumK SA hv R h hA).res K L hKL ≫ gHom SA hv R h L t lam hA =
      gHom SA hv R h K t lam hA ≫ (virtualAbs (closedAtlas SA hv t) R h).res (closedK SA K t)
        (closedK SA L t) (Set.preimage_mono hKL) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (gMap_res SA hv R h K t lam hKL q x).symm

include h in
theorem point_gen (hlo : GA.LocallyOrientable SA.atlas) (hA : CoboundaryAnticommute SA) (s : S)
    (lam : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ) (y : X)
    (hy : y ∈ closedStratum SA.baseStrata s) :
    ∃ a : (stratumTotal SA hv R h ⟨{y}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (gHom SA hv R h ⟨{y}, isCompact_singleton⟩ s lam hA) 0).hom a) := by
  rcases eq_or_lt_of_le (show SA.baseStrata.level y ≤ s from hy) with hy' | hy'
  · exact level_gen SA hv R h hA hlo s lam y hy'
  · exact corner_gen SA hv R h s hlo hA lam y hy'

theorem orientationSquare (F : StratumFrames SA) :
    StratumOrientationSquareStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) := by
  intro hlo hA hI O u e _ j hj s O' u' e' _ j' hj' lam
  have hZ := hj.1
  have hZ' := hj'.1
  have hlo_s : GA.LocallyOrientable (closedAtlas SA hv s) := closed_orientable SA hv hlo s
  have hKx : ∀ x : ↥(closedStratum SA.baseStrata s),
      closedK SA ⟨{x.val}, isCompact_singleton⟩ s = ⟨{x}, isCompact_singleton⟩ := by
    intro x
    apply Subtype.ext
    ext z
    change z.val ∈ ({x.val} : Set X) ↔ z ∈ ({x} : Set _)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have pt : ∀ x : ↥(closedStratum SA.baseStrata s), ∃ ν : O.fiber x.val ≃ₗ[R] O'.fiber x,
      ∀ z : (stratumTotal SA hv R h ⟨{x.val}, isCompact_singleton⟩ hA).homology 0,
        valueAt O' ∅ (closedK SA ⟨{x.val}, isCompact_singleton⟩ s) x rfl
            (zerothMap j' (closedK SA ⟨{x.val}, isCompact_singleton⟩ s)
              (HomologicalComplex.homologyMap
                (gHom SA hv R h ⟨{x.val}, isCompact_singleton⟩ s lam hA) 0 z)) =
          ν (valueAt O ∅ ⟨{x.val}, isCompact_singleton⟩ x.val rfl
            (zerothMap j ⟨{x.val}, isCompact_singleton⟩ (HomologicalComplex.homologyMap
              (stratumProjectionMap SA hv R h ⟨{x.val}, isCompact_singleton⟩ F hA hI) 0 z))) := by
    intro x
    let Kx : KSet X := ⟨{x.val}, isCompact_singleton⟩
    let A : (stratumTotal SA hv R h Kx hA).homology 0 →ₗ[R] O.fiber x.val :=
      (valueAt O ∅ Kx x.val rfl).hom ∘ₗ (zerothMap j Kx).hom ∘ₗ
        (HomologicalComplex.homologyMap (stratumProjectionMap SA hv R h Kx F hA hI) 0).hom
    have hAb : Function.Bijective A :=
      (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O x.val).comp
        ((hZ Kx).comp (projection_point_bijective SA hv R h F hlo hA hI x.val))
    let B : (stratumTotal SA hv R h Kx hA).homology 0 →ₗ[R] O'.fiber x :=
      (valueAt O' ∅ (closedK SA Kx s) x rfl).hom ∘ₗ (zerothMap j' (closedK SA Kx s)).hom ∘ₗ
        (HomologicalComplex.homologyMap (gHom SA hv R h Kx s lam hA) 0).hom
    obtain ⟨fib⟩ := fiber_rank O x.val
    have hg : Gen (R := R) ((LinearEquiv.ofBijective A hAb).symm (fib 1)) := by
      have e1 : A ((LinearEquiv.ofBijective A hAb).symm (fib 1)) = fib 1 :=
        (LinearEquiv.ofBijective A hAb).apply_symm_apply (fib 1)
      refine gen_of_map A hAb.1 ?_
      rw [e1]
      exact gen_map fib.toLinearMap fib.surjective gen_self
    have ptN : Nonempty (R ≃ₗ[R]
        (((virtualAbs (closedAtlas SA hv s) R h).obj (closedK SA Kx s)).homology 0)) := by
      rw [hKx x]
      exact abs_point (closedAtlas SA hv s) h hlo_s x
    obtain ⟨eN⟩ := ptN
    obtain ⟨a, ha⟩ := point_gen SA hv R h hlo hA s lam x.val x.property
    have Hg := bijective_of_cyclic _ eN _ hg a ha
    have hBb : Function.Bijective B :=
      (valueAt_bij_of_eq O' x (closedK SA Kx s) (hKx x) rfl).comp ((hZ' _).comp Hg)
    refine ⟨(LinearEquiv.ofBijective A hAb).symm.trans (LinearEquiv.ofBijective B hBb),
      fun z => ?_⟩
    have e2 : (LinearEquiv.ofBijective A hAb).symm (A z) = z :=
      (LinearEquiv.ofBijective A hAb).symm_apply_apply z
    show B z = (LinearEquiv.ofBijective B hBb) ((LinearEquiv.ofBijective A hAb).symm (A z))
    rw [e2]
    rfl
  choose ν hν using pt
  refine ⟨ν, fun K => ⟨gHom SA hv R h K s lam hA, fun q x => rfl, fun z x hx => ?_⟩⟩
  have hsub : ({x.val} : Set X) ⊆ K.1 := Set.singleton_subset_iff.mpr hx
  have hsub' : (closedK SA ⟨{x.val}, isCompact_singleton⟩ s).1 ⊆ (closedK SA K s).1 :=
    Set.preimage_mono hsub
  have l := valueAt_zerothMap_res O' j' (closedK SA K s)
    (closedK SA ⟨{x.val}, isCompact_singleton⟩ s) hsub' x hx rfl (hKx x)
    (HomologicalComplex.homologyMap (gHom SA hv R h K s lam hA) 0 z)
  have r := valueAt_zerothMap_res O j K ⟨{x.val}, isCompact_singleton⟩ hsub x.val hx rfl rfl
    (HomologicalComplex.homologyMap (stratumProjectionMap SA hv R h K F hA hI) 0 z)
  have nl : HomologicalComplex.homologyMap ((virtualAbs (closedAtlas SA hv s) R h).res
        (closedK SA K s) (closedK SA ⟨{x.val}, isCompact_singleton⟩ s) hsub') 0
        (HomologicalComplex.homologyMap (gHom SA hv R h K s lam hA) 0 z) =
      HomologicalComplex.homologyMap
        (gHom SA hv R h ⟨{x.val}, isCompact_singleton⟩ s lam hA) 0
        (HomologicalComplex.homologyMap
          ((stratumK SA hv R h hA).res K ⟨{x.val}, isCompact_singleton⟩ hsub) 0 z) := by
    have e1 := gHom_res SA hv R h K (L := ⟨{x.val}, isCompact_singleton⟩) hsub s lam hA
    have e' := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) e1
    simp only [HomologicalComplex.homologyMap_comp] at e'
    exact (ConcreteCategory.congr_hom e' z).symm
  have nr : HomologicalComplex.homologyMap ((virtualAbs SA.atlas R h).res K
        ⟨{x.val}, isCompact_singleton⟩ hsub) 0
        (HomologicalComplex.homologyMap (stratumProjectionMap SA hv R h K F hA hI) 0 z) =
      HomologicalComplex.homologyMap
        (stratumProjectionMap SA hv R h ⟨{x.val}, isCompact_singleton⟩ F hA hI) 0
        (HomologicalComplex.homologyMap
          ((stratumK SA hv R h hA).res K ⟨{x.val}, isCompact_singleton⟩ hsub) 0 z) := by
    have e1 := (projK SA hv R h hA F hI).naturality K ⟨{x.val}, isCompact_singleton⟩ hsub
    have e' := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) e1
    simp only [HomologicalComplex.homologyMap_comp] at e'
    exact (ConcreteCategory.congr_hom e' z).symm
  refine l.trans ?_
  rw [nl]
  refine (hν x _).trans (congrArg (ν x) ?_)
  rw [← nr]
  exact r.symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
