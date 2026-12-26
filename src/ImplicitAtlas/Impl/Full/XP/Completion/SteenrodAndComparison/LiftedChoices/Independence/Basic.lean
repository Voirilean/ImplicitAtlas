import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Class
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Cech

/-!
# Independence of the lifted virtual class from the choices

Pardon, arXiv:1309.2370v6, §5.2 (Lemmas 5.2.1–5.2.2) and (5.4): a map of virtual cochains
compatible with (4.2.12), the trace and the orientation identification preserves the class.  The
two virtual resolutions have K-projective models of the same relative Čech cochains, hence are
compared by a unique map of `K(R)`.  The lifts `μ` are compatible with it because the augmented
truncation is a quasi-isomorphism (purity), and the representatives `y` are then compared by
naturality of the virtual class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A square of zeroth maps gives a square of coefficient arrows. -/
theorem zeroth_square {F F' : HA.KComplex R X} {G G' : HA.CompactModule R X}
    (φ : HA.KArrow F' F) (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (j' : HA.KArrow (HA.degreeZero F') (HA.CompactCech.moduleKComplex G')) (u : G'.Hom G)
    (hj : ∀ (K : KSet X) (z : (F'.obj K).homology 0),
      VA.zerothMap j K (HomologicalComplex.homologyMap (φ.app K) 0 z) =
        u.app (op K) (VA.zerothMap j' K z)) :
    HA.KArrow.comp (HA.CompactCech.zeroKMap φ) j = HA.KArrow.comp j' (singleMap u) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  refine HomologicalComplex.from_single_hom_ext ?_
  have h1 : VA.zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap φ) j) K =
      HomologicalComplex.homologyMap (φ.app K) 0 ≫ VA.zerothMap j K := by
    unfold VA.zerothMap
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F'.obj K).homology 0)).inv ≫
        (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
          (HomologicalComplex.homologyMap (φ.app K) 0)).f 0 ≫ (j.app K).f 0) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).hom = _
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h2 : VA.zerothMap (HA.KArrow.comp j' (singleMap u)) K =
      VA.zerothMap j' K ≫ u.app (op K) := by
    unfold VA.zerothMap
    change _ ≫ ((j'.app K).f 0 ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (u.app (op K))).f 0) ≫ _ = _
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have h3 : VA.zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap φ) j) K =
      VA.zerothMap (HA.KArrow.comp j' (singleMap u)) K := by
    rw [h1, h2]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => hj K z)
  unfold VA.zerothMap at h3
  exact (cancel_epi _).mp ((cancel_mono _).mp ((Category.assoc _ _ _).trans
    (h3.trans (Category.assoc _ _ _).symm)))

theorem singleMap_comp' {F G H : HA.CompactModule R X} (u : F.Hom G) (v : G.Hom H) :
    HA.KArrow.comp (singleMap u) (singleMap v) = singleMap (u ≫ v) :=
  HA.KArrow.ext _ _ fun K =>
    ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map_comp
      (u.app (op K)) (v.app (op K))).symm

/-- The maps of relative cochains into the fibres over two equal pairs. -/
theorem fiber_transport (O : GA.OrientationSystem X R)
    (p p' : DR.ClosedPair (VA.orientationSections O ∅)) [CompactSpace ↥p.Y] [CompactSpace ↥p'.Y]
    (hp : p' = p) (u : (VA.orientationSections O p'.Y).Hom (VA.orientationSections O p.Y))
    (hu : u ≫ VirtualClass.relInclusion O p = VirtualClass.relInclusion O p') :
    toFiber (DR.closedRestriction p') (kMap (VirtualClass.relMap O p'))
        (VirtualClass.rel_vanishes O p') ≫ eqToHom (congrArg DR.relativeCech hp) =
      kMap (singleMap u) ≫ toFiber (DR.closedRestriction p) (kMap (VirtualClass.relMap O p))
        (VirtualClass.rel_vanishes O p) := by
  subst hp
  have e : kMap (singleMap u) ≫ kMap (VirtualClass.relMap O p') =
      kMap (VirtualClass.relMap O p') := by
    rw [VirtualClass.kMap_comp_eq]
    change kMap (HA.KArrow.comp (singleMap u) (singleMap (VirtualClass.relInclusion O p'))) = _
    rw [singleMap_comp', hu]
  rw [eqToHom_refl]
  refine (Category.comp_id _).trans ?_
  ext i x
  exact Prod.ext (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e i) x).symm rfl

theorem sameClass_of_map {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X ι' d)
    (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
    (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
    (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O) (hp : I'.pair = I.pair)
    (hsub : A.boundary ⊆ A'.boundary)
    (r : HA.KArrow (VA.virtualRel A' R h') (VA.virtualRel A R h))
    (m : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ)
    (hpush : DR.Homotopic
      (VA.Offset.translateMap d (r.app (VA.fullSupport X)) ≫ VA.virtualPush A R h)
      (VA.virtualPush A' R h' ≫ m))
    (hτ : ∀ x, I.τ (HomologicalComplex.homologyMap m 0 x) = I'.τ x)
    (hj : ∀ (K : KSet X) (z : ((VA.virtualRel A' R h').obj K).homology 0),
      VA.zerothMap I.j K (HomologicalComplex.homologyMap (r.app K) 0 z) =
        (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K) (VA.zerothMap I'.j K z))
    (W : VirtualResolution I) (W' : VirtualResolution I') : SameClass W W' hp := by
  haveI : CompactSpace ↥I.pair.Y := inferInstanceAs (CompactSpace ↥A.boundary)
  haveI : CompactSpace ↥I'.pair.Y := inferInstanceAs (CompactSpace ↥A'.boundary)
  have heq : HA.isQuasiIso (eqToHom (congrArg DR.relativeCech hp)) := fun q => by
    have : IsIso (HomologicalComplex.homologyMap (eqToHom (congrArg DR.relativeCech hp)) q) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isIso
        (eqToHom (congrArg DR.relativeCech hp))
    exact (asIso (HomologicalComplex.homologyMap
      (eqToHom (congrArg DR.relativeCech hp)) q)).toLinearEquiv.bijective
  constructor
  · obtain ⟨α, hα⟩ := DR.KProjective.comp_quasiIso_surjective W'.projective W.φ W.quasi
      (DR.KHom.mk (W'.φ ≫ eqToHom (congrArg DR.relativeCech hp)))
    obtain ⟨a, rfl⟩ := DR.KHom.exists_rep α
    have ha : DR.Homotopic (a ≫ W.φ) (W'.φ ≫ eqToHom (congrArg DR.relativeCech hp)) :=
      DR.KHom.mk_eq_mk.1 hα
    refine ⟨a, fun q => ?_, ha⟩
    have e := DR.CompactDual.Resolution.homologyMap_eq_of_homotopic ha q
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at e
    have b : Function.Bijective (HomologicalComplex.homologyMap a q ≫
        HomologicalComplex.homologyMap W.φ q) := by
      rw [e]
      exact (heq q).comp (W'.quasi q)
    exact (Function.Bijective.of_comp_iff' (W.quasi q) _).mp b
  · intro a ha
    have hμ₀ : DR.Homotopic (W'.μ₀ ≫ kMap (HA.CompactCech.zeroKMap r)) (a ≫ W.μ₀) := by
      have hjq : IsIso (kMap I.j) :=
        VirtualClass.kMap_isIso I.j fun K => VirtualClass.single_isIso _ (I.identifies.1 K)
      have hq : HA.isQuasiIso (kMap I.j ≫
          toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
            (VirtualClass.rel_vanishes O I.pair)) := fun q => by
        have : IsIso (HomologicalComplex.homologyMap (kMap I.j) q) :=
          (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isIso
            (kMap I.j)
        rw [HomologicalComplex.homologyMap_comp]
        exact (VirtualClass.rel_quasi O I.pair q).comp
          (asIso (HomologicalComplex.homologyMap (kMap I.j) q)).toLinearEquiv.bijective
      apply DR.KHom.mk_eq_mk.1
      refine DR.KProjective.comp_quasiIso_injective W'.projective _ hq ?_
      rw [DR.KHom.comp_mk, DR.KHom.comp_mk, DR.KHom.mk_eq_mk]
      have hu : HA.alphaToCompactMap (VA.coeffInclusion O hsub) ≫
          VirtualClass.relInclusion O I.pair = VirtualClass.relInclusion O I'.pair := by
        change HA.alphaToCompactMap (VA.coeffInclusion O hsub) ≫
            HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A.boundary)) =
          HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset A'.boundary))
        rw [← HA.alphaToCompactMap_comp]
        rfl
      have t := fiber_transport O I.pair I'.pair hp
        (HA.alphaToCompactMap (VA.coeffInclusion O hsub)) hu
      have e : (W'.μ₀ ≫ kMap (HA.CompactCech.zeroKMap r)) ≫ (kMap I.j ≫
            toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
              (VirtualClass.rel_vanishes O I.pair)) =
          (W'.μ₀ ≫ kMap I'.j ≫
            toFiber (DR.closedRestriction I'.pair) (kMap (VirtualClass.relMap O I'.pair))
              (VirtualClass.rel_vanishes O I'.pair)) ≫
            eqToHom (congrArg DR.relativeCech hp) := by
        have s : kMap (HA.CompactCech.zeroKMap r) ≫ kMap I.j =
            kMap I'.j ≫ kMap (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O hsub))) := by
          rw [VirtualClass.kMap_comp_eq, VirtualClass.kMap_comp_eq]
          exact congrArg kMap (zeroth_square r I.j I'.j _ hj)
        calc _ = W'.μ₀ ≫ (kMap (HA.CompactCech.zeroKMap r) ≫ kMap I.j) ≫
              toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
                (VirtualClass.rel_vanishes O I.pair) := by simp only [Category.assoc]
          _ = W'.μ₀ ≫ kMap I'.j ≫
              (kMap (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O hsub))) ≫
                toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
                  (VirtualClass.rel_vanishes O I.pair)) := by
              rw [s]
              simp only [Category.assoc]
          _ = _ := by
              rw [← t]
              simp only [Category.assoc]
      have l' : DR.Homotopic ((W'.μ₀ ≫ kMap I'.j ≫
            toFiber (DR.closedRestriction I'.pair) (kMap (VirtualClass.relMap O I'.pair))
              (VirtualClass.rel_vanishes O I'.pair)) ≫ eqToHom (congrArg DR.relativeCech hp))
          (W'.φ ≫ eqToHom (congrArg DR.relativeCech hp)) :=
        (DR.homotopic_symm W'.lifts).comp (DR.homotopic_refl _)
      have l : DR.Homotopic ((a ≫ W.μ₀) ≫ (kMap I.j ≫
            toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
              (VirtualClass.rel_vanishes O I.pair))) (a ≫ W.φ) := by
        rw [Category.assoc]
        exact (DR.homotopic_refl a).comp (DR.homotopic_symm W.lifts)
      rw [e]
      exact DR.homotopic_trans l' (DR.homotopic_trans (DR.homotopic_symm ha)
        (DR.homotopic_symm l))
    have hμ : DR.Homotopic (a ≫ W.μ) (W'.μ ≫ r.app (VA.fullSupport X)) := by
      apply DR.KHom.mk_eq_mk.1
      refine DR.KProjective.comp_quasiIso_injective W'.projective _
        (PureAugment.proved R A h O I) ?_
      rw [DR.KHom.comp_mk, DR.KHom.comp_mk, DR.KHom.mk_eq_mk]
      have e1 : DR.Homotopic ((a ≫ W.μ) ≫ kAug (VA.virtualRel A R h) ≫
            kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h)))
          ((a ≫ W.μ₀) ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h))) := by
        rw [Category.assoc, Category.assoc]
        exact (DR.homotopic_refl a).comp (DR.homotopic_symm W.augments)
      have e2 : DR.Homotopic
          ((a ≫ W.μ₀) ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h)))
          ((W'.μ₀ ≫ kMap (HA.CompactCech.zeroKMap r)) ≫
            kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h))) :=
        (DR.homotopic_symm hμ₀).comp (DR.homotopic_refl _)
      have s1 : (W'.μ₀ ≫ kMap (HA.CompactCech.zeroKMap r)) ≫
            kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h)) =
          (W'.μ₀ ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A' R h'))) ≫
            kMap (HA.CompactCech.truncKMap r) := by
        rw [Category.assoc, Category.assoc, VirtualClass.kMap_comp_eq, VirtualClass.kMap_comp_eq,
          HA.CompactCech.PairConnect.comp_zeroArrow]
      have e3 : DR.Homotopic
          ((W'.μ₀ ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A' R h'))) ≫
            kMap (HA.CompactCech.truncKMap r))
          ((W'.μ ≫ kAug (VA.virtualRel A' R h') ≫
              kMap (HA.CompactCech.truncArrow (VA.virtualRel A' R h'))) ≫
            kMap (HA.CompactCech.truncKMap r)) :=
        W'.augments.comp (DR.homotopic_refl _)
      have s2 : (W'.μ ≫ kAug (VA.virtualRel A' R h') ≫
              kMap (HA.CompactCech.truncArrow (VA.virtualRel A' R h'))) ≫
            kMap (HA.CompactCech.truncKMap r) =
          (W'.μ ≫ r.app (VA.fullSupport X)) ≫ kAug (VA.virtualRel A R h) ≫
            kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h)) := by
        have n : kMap (HA.CompactCech.truncArrow (VA.virtualRel A' R h')) ≫
              kMap (HA.CompactCech.truncKMap r) =
            kMap r ≫ kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h)) := by
          rw [VirtualClass.kMap_comp_eq, VirtualClass.kMap_comp_eq,
            HA.CompactCech.PairConnect.comp_truncArrow]
        have k : kAug (VA.virtualRel A' R h') ≫ kMap r =
            r.app (VA.fullSupport X) ≫ kAug (VA.virtualRel A R h) :=
          VirtualClass.kAug_natural r
        simp only [Category.assoc]
        rw [n, reassoc_of% k]
      rw [s1] at e2
      rw [s2] at e3
      exact DR.homotopic_trans e1 (DR.homotopic_trans e2 e3)
    exact Naturality.class_naturality W W' (r.app (VA.fullSupport X)) m a hpush hτ hμ

theorem proved :
    (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ}
      (A : GA.Atlas X ι d) (A' : GA.Atlas X ι' d)
      (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
      (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O) (hp : I'.pair = I.pair)
      (hsub : A.boundary ⊆ A'.boundary)
      (r : HA.KArrow (VA.virtualRel A' R h') (VA.virtualRel A R h))
      (m : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ),
      DR.Homotopic
          (VA.Offset.translateMap d (r.app (VA.fullSupport X)) ≫ VA.virtualPush A R h)
          (VA.virtualPush A' R h' ≫ m) →
      (∀ x, I.τ (HomologicalComplex.homologyMap m 0 x) = I'.τ x) →
      (∀ (K : KSet X) (z : ((VA.virtualRel A' R h').obj K).homology 0),
        VA.zerothMap I.j K (HomologicalComplex.homologyMap (r.app K) 0 z) =
          (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K) (VA.zerothMap I'.j K z)) →
      ∀ (W : VirtualResolution I) (W' : VirtualResolution I'), SameClass W W' hp) ∧
    (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), IndependenceStatement I) := by
  constructor
  · intro R _ X _ _ _ ι ι' _ _ _ _ d A A' h h' O _ _ I I' hp hsub r m hpush hτ hj W W'
    exact sameClass_of_map A A' h h' O I I' hp hsub r m hpush hτ hj W W'
  · intro R _ X _ _ _ ι _ _ d A h O _ I W W'
    refine sameClass_of_map A A h h O I I rfl (Set.Subset.refl _) (HA.KArrow.id _) (𝟙 _)
      ?_ ?_ ?_ W W'
    · rw [Category.comp_id]
      have e : VA.Offset.translateMap d
          ((HA.KArrow.id (VA.virtualRel A R h)).app (VA.fullSupport X)) = 𝟙 _ := rfl
      rw [e, Category.id_comp]
      exact DR.homotopic_refl _
    · intro x
      rw [HomologicalComplex.homologyMap_id]
      rfl
    · intro K z
      have e : HA.alphaToCompactMap (VA.coeffInclusion O (Set.Subset.refl A.boundary)) =
          𝟙 (VA.orientationSections O A.boundary).diagram :=
        HA.alphaToCompactMap_id (VA.vanishingOpen O A.boundary)
      rw [e]
      change VA.zerothMap I.j K (HomologicalComplex.homologyMap
        (𝟙 ((VA.virtualRel A R h).obj K)) 0 z) = VA.zerothMap I.j K z
      rw [HomologicalComplex.homologyMap_id]
      rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence
end
