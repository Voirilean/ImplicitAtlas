import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Local
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic

/-!
# Additivity of the virtual fundamental functional on a disjoint union

The comparison of the union projects to the comparisons of the two pieces, and the pushforward of
the union is the sum of the pushforwards of the pieces.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Piece

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d) [Fintype ι]
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {Q : GA.PreAtlas Y lab} (B : Piece Q S) (hQ : Q.Valid d) (h : GA.UnitsAt lab R)

theorem isClosedEmbedding_j : IsClosedEmbedding A.j :=
  A.j.continuous.isClosedEmbedding A.hj.injective

/-- The projection of virtual cochains to the piece, as a map of `K`-complexes. -/
def rhoArrow (W : Splits A B) :
    HA.KArrow (VA.virtualRel (GA.Atlas.ofPre S hS) R h)
      (dK A.j (VA.virtualRel (GA.Atlas.ofPre P hP) R h)) where
  app K := A.rho B hP hQ hS R h W K
  naturality K K' hK := A.rho_res B hP hQ hS R h W K K' hK

variable (OA : GA.OrientationSystem X R) (OC : GA.OrientationSystem Z R)
  (θ : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).Hom
    (HA.directOpen A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)))

/-- Restriction of compact sections followed by the comparison of direct images. -/
def sigma : HA.KArrow (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary)
    (dK A.j (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary)) :=
  HA.KArrow.comp (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ))
    (theta A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary))

variable (jA : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre P hP) R h))
    (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary))
  (jC : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre S hS) R h))
    (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary))

theorem app_f_zero {W : Type} [TopologicalSpace W] {F : HA.KComplex R W}
    {G : HA.CompactModule R W} (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (K : KSet W) :
    (j.app K).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).hom ≫
        VA.zerothMap j K ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).inv := by
  unfold VA.zerothMap
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
  exact (Category.comp_id _).symm

/-- The identifications commute with the projection to the piece. -/
theorem square (W : Splits A B)
    (hstar : ∀ K : KSet Z,
      HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W K) 0 ≫ VA.zerothMap jA (A.pre K) =
        VA.zerothMap jC K ≫ A.sig0 hP hS OA OC θ K) :
    HA.KArrow.comp (HA.CompactCech.zeroKMap (A.rhoArrow hP hS B hQ h W)) (dArrow A.j jA) =
      HA.KArrow.comp jC (A.sigma hP hS OA OC θ) := by
  apply HA.KArrow.ext
  intro K
  apply HomologicalComplex.from_single_hom_ext
  change ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W K) 0)).f 0 ≫
      (jA.app (A.pre K)).f 0 =
    (jC.app K).f 0 ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HA.aroundStalkMap θ K.1)).f 0 ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (aroundPreimage A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) K.1)).f 0
  have e1 := app_f_zero (R := R) jA (A.pre K)
  have e2 := app_f_zero (R := R) jC K
  rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self,
    HomologicalComplex.single_map_f_self, e1, e2]
  have e3 := hstar K
  unfold sig0 at e3
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e3]
  rfl

/-- The comparison of the union projects to that of the piece. -/
theorem transfer (W : Splits A B)
    (hstar : ∀ K : KSet Z,
      HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W K) 0 ≫ VA.zerothMap jA (A.pre K) =
        VA.zerothMap jC K ≫ A.sig0 hP hS OA OC θ K)
    (cA : ((VA.virtualRel (GA.Atlas.ofPre P hP) R h).obj (VA.fullSupport X)).homology d ≃ₗ[R]
      HA.compactCechH (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) d)
    (cC : ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)).homology d ≃ₗ[R]
      HA.compactCechH (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary) d)
    (sqA : VA.comparisonSquare (VA.virtualRel (GA.Atlas.ofPre P hP) R h)
      (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) jA d cA)
    (sqC : VA.comparisonSquare (VA.virtualRel (GA.Atlas.ofPre S hS) R h)
      (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary) jC d cC)
    (pureA : HA.comparison (VA.virtualRel (GA.Atlas.ofPre P hP) R h))
    (a'' : HA.compactCechH (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary) d)
    (a : HA.compactCechH (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) d)
    (hpush : PushCorresponds A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) d
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ)) d a'') a) :
    cA ((HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W (VA.fullSupport Z)) d).hom
      (cC.symm a'')) = a := by
  let FA := VA.virtualRel (GA.Atlas.ofPre P hP) R h
  let FC := VA.virtualRel (GA.Atlas.ofPre S hS) R h
  let ρ : HA.KArrow FC (dK A.j FA) := A.rhoArrow hP hS B hQ h W
  let z := cC.symm a''
  obtain ⟨w, hw1, hw2⟩ := sqC z
  have hw3 : HA.CompactCech.coefficient jC d w = a'' := hw2.trans (cC.apply_symm_apply a'')
  let wA := HA.CompactCech.pullback A.j (HA.CompactCech.zeroKComplex FA) d
    (HA.CompactCech.coefficient (HA.CompactCech.zeroKMap ρ) d w)
  let zA : (FA.obj (VA.fullSupport X)).homology d :=
    (HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W (VA.fullSupport Z)) d).hom z
  have e1 : HA.CompactCech.coefficient (HA.CompactCech.zeroArrow FA) d wA =
      HA.CompactCech.coefficient (HA.CompactCech.truncArrow FA) d
        (HA.CompactCech.augment FA d zA) := by
    refine (pullback_coefficient A.j (HA.CompactCech.zeroArrow FA) d
      (HA.CompactCech.coefficient (HA.CompactCech.zeroKMap ρ) d w)).symm.trans ?_
    have n1 : HA.CompactCech.coefficient (dArrow A.j (HA.CompactCech.zeroArrow FA)) d
          (HA.CompactCech.coefficient (HA.CompactCech.zeroKMap ρ) d w) =
        HA.CompactCech.coefficient (HA.CompactCech.truncKMap ρ) d
          (HA.CompactCech.coefficient (HA.CompactCech.zeroArrow FC) d w) := by
      have c1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.CompactCech.zeroKMap ρ) (HA.CompactCech.zeroArrow (dK A.j FA)) d) w
      have c2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.CompactCech.zeroArrow FC) (HA.CompactCech.truncKMap ρ) d) w
      have n := congrArg (fun t => HA.CompactCech.coefficient t d w)
        (ImplicitAtlas.Full.EQ.zeroArrow_natural ρ)
      exact c1.symm.trans (n.trans c2)
    have n2 : HA.CompactCech.coefficient (HA.CompactCech.truncKMap ρ) d
          (HA.CompactCech.coefficient (HA.CompactCech.truncArrow FC) d
            (HA.CompactCech.augment FC d z)) =
        HA.CompactCech.coefficient (dArrow A.j (HA.CompactCech.truncArrow FA)) d
          (HA.CompactCech.coefficient ρ d (HA.CompactCech.augment FC d z)) := by
      have c1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        (HA.CompactCech.truncArrow FC) (HA.CompactCech.truncKMap ρ) d)
        (HA.CompactCech.augment FC d z)
      have c2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
        ρ (HA.CompactCech.truncArrow (dK A.j FA)) d) (HA.CompactCech.augment FC d z)
      have n := congrArg (fun t => HA.CompactCech.coefficient t d
        (HA.CompactCech.augment FC d z)) (ImplicitAtlas.Full.EQ.truncArrow_natural ρ)
      exact c1.symm.trans (n.symm.trans c2)
    have n3 : HA.CompactCech.coefficient ρ d (HA.CompactCech.augment FC d z) =
        HA.CompactCech.augment (dK A.j FA) d zA :=
      ImplicitAtlas.Full.EQ.augment_natural ρ d z
    refine (congrArg (HA.CompactCech.pullback A.j (HA.CompactCech.truncKComplex FA) d)
      (n1.trans ((congrArg (HA.CompactCech.coefficient (HA.CompactCech.truncKMap ρ) d) hw1).trans
        (n2.trans (congrArg (HA.CompactCech.coefficient
          (dArrow A.j (HA.CompactCech.truncArrow FA)) d) n3))))).trans ?_
    refine (pullback_coefficient A.j (HA.CompactCech.truncArrow FA) d
      (HA.CompactCech.augment (dK A.j FA) d zA)).trans ?_
    exact congrArg (HA.CompactCech.coefficient (HA.CompactCech.truncArrow FA) d)
      (pullback_augment A.j FA d zA)
  have e2 : HA.CompactCech.coefficient jA d wA = a := by
    have ha := eq_of_push A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) d _ a hpush
    refine Eq.trans ?_ ha.symm
    refine (pullback_coefficient A.j jA d
      (HA.CompactCech.coefficient (HA.CompactCech.zeroKMap ρ) d w)).symm.trans ?_
    refine congrArg (HA.CompactCech.pullback A.j
      (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) d) ?_
    have c1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroKMap ρ) (dArrow A.j jA) d) w
    have c2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      jC (A.sigma hP hS OA OC θ) d) w
    have c3 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ))
      (theta A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)) d) a''
    have n := congrArg (fun t => HA.CompactCech.coefficient t d w)
      (A.square hP hS B hQ h OA OC θ jA jC W hstar)
    refine c1.symm.trans (n.trans (c2.trans ?_))
    exact (congrArg (HA.CompactCech.coefficient (A.sigma hP hS OA OC θ) d) hw3).trans c3
  obtain ⟨w', hw1', hw2'⟩ := sqA zA
  have hw : w' = wA := by
    obtain ⟨_, _, h3⟩ := pureA d
    exact h3.1 (hw1'.trans e1.symm)
  exact hw2'.symm.trans ((congrArg (HA.CompactCech.coefficient jA d) hw).trans e2)

/-- The pushforward classes add. -/
theorem pushClass_add (W : Splits A B)
    (z : ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)).homology d) :
    (show (VA.vectorMinus R lab Finset.univ).homology 0 from
        VA.virtualPushClass (GA.Atlas.ofPre S hS) R h z) =
      (show (VA.vectorMinus R lab Finset.univ).homology 0 from
          VA.virtualPushClass (GA.Atlas.ofPre P hP) R h
            ((HomologicalComplex.homologyMap
              (A.rho B hP hQ hS R h W (VA.fullSupport Z)) d).hom z)) +
        (show (VA.vectorMinus R lab Finset.univ).homology 0 from
          VA.virtualPushClass (GA.Atlas.ofPre Q hQ) R h
            ((HomologicalComplex.homologyMap
              (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z)) d).hom z)) := by
  have tn : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L)
      (g : VA.Offset.translate d L ⟶ VA.vectorMinus R lab Finset.univ) (x : K.homology d),
      (HomologicalComplex.homologyMap (VA.Offset.translateMap d f ≫ g) 0).hom
          ((translateHomologyIso K d).inv.hom x) =
        (HomologicalComplex.homologyMap g 0).hom
          ((translateHomologyIso L d).inv.hom ((HomologicalComplex.homologyMap f d).hom x)) := by
    intro K L f g x
    have n : (translateHomologyIso K d).inv ≫
        HomologicalComplex.homologyMap (VA.Offset.translateMap d f) 0 =
        HomologicalComplex.homologyMap f d ≫ (translateHomologyIso L d).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact Shc.translate_natural R f d
    rw [HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap g 0).hom (ConcreteCategory.congr_hom n x)
  have s := A.push_sum B hP hQ hS R h W
  have s' := congrArg (fun m : VA.Offset.translate d
        ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)) ⟶
        VA.vectorMinus R lab Finset.univ => (HomologicalComplex.homologyMap m 0).hom
    ((translateHomologyIso ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj
      (VA.fullSupport Z)) d).inv.hom z)) s
  refine s'.trans ?_
  refine Eq.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Functor.map_add (HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
      (ComplexShape.up ℤ) 0))) _) ?_
  exact congrArg₂ (· + ·)
    (tn (A.rho B hP hQ hS R h W (VA.fullSupport Z))
      (VA.virtualPush (GA.Atlas.ofPre P hP) R h) z)
    (tn (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z))
      (VA.virtualPush (GA.Atlas.ofPre Q hQ) R h) z)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Piece
end
