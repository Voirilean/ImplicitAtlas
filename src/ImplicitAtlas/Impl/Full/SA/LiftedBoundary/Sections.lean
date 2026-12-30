import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Arrow
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Pull
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Basic

/-! Comparing the boundary part of (4.4.4) with the closed-pair restriction. -/
open CategoryTheory Opposite
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
open RigidCech HA.CompactCech
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
  [CompactSpace ↥A.boundary]

def bdMapK : HA.KArrow (VA.virtualBoundary A R h)
    (RigidCech.kPush (GA.boundaryInclusion A) (VA.virtualRel (dA A) R h)) where
  app K := (bdIso A R h K).hom
  naturality K L e := bdIso_res A R h K L e

def projection (φ : VA.VirtualCone A R h) :=
  (Connect.projArrow A R h φ).comp (bdMapK A R h)

def sectionsMap : HA.KArrow (RigidCech.singleK (VA.boundarySections A R Obd))
    (RigidCech.kPush (GA.boundaryInclusion A) (RigidCech.singleK (VA.orientationSections Obd ∅))) where
  app K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
    (VA.aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1 ≫
      HA.aroundStalkMap (vanishingRetract Obd) (GA.boundaryInclusion A ⁻¹' K.1))
  naturality K L e := by
    let sg := CochainComplex.singleFunctor (ModuleCat.{0} R) 0
    change sg.map (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) e) ≫
        sg.map (VA.aroundPreimage (GA.boundaryInclusion A) Obd.openModule L.1 ≫
          HA.aroundStalkMap (vanishingRetract Obd) (GA.boundaryInclusion A ⁻¹' L.1)) =
      sg.map (VA.aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1 ≫
          HA.aroundStalkMap (vanishingRetract Obd) (GA.boundaryInclusion A ⁻¹' K.1)) ≫
        sg.map (HA.aroundRes (VA.vanishingOpen Obd ∅)
          (Set.preimage_mono (f := GA.boundaryInclusion A) e))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
      aroundPreimage_res, Category.assoc, HA.aroundRes_stalkMap, Category.assoc]

def coeffMap := (singleMap (VA.orientationShortComplex A R O hb Obd e he eb heb).v).comp
  (sectionsMap A R Obd)

theorem restriction_comp (I : VirtualInput A R h O) :
    DR.closedRestriction I.pair ≫ kMap (singleMap (theta A R O hb Obd e he eb heb)) =
      kMap (coeffMap A R O hb Obd e he eb heb) ≫ RigidCech.kCechPull (GA.boundaryInclusion A)
        (RigidCech.singleK (VA.orientationSections Obd ∅)) := by
  refine restriction_pull I.pair (G := VA.orientationSections Obd ∅)
    (theta A R O hb Obd e he eb heb) (coeffMap A R O hb Obd e he eb heb) ?_
  intro K L t
  let U := VA.vanishingIncl O ∅ ≫ GA.boundaryRestriction A hb O Obd e he eb heb
  let S := (DR.subspaceMap A.boundary L).1
  let i := GA.boundaryInclusion A
  have st : S ⊆ K.1 := t
  have js : L.1 ⊆ i ⁻¹' S := fun x hx => ⟨x, hx, rfl⟩
  have jk : L.1 ⊆ i ⁻¹' K.1 := js.trans (Set.preimage_mono st)
  let sg := CochainComplex.singleFunctor (ModuleCat.{0} R) 0
  change sg.map (HA.aroundRes (VA.vanishingOpen O ∅) st) ≫
      sg.map ((HA.aroundStalkMap U S ≫ VA.aroundPreimage i Obd.openModule S ≫
        HA.aroundRes Obd.openModule js) ≫ HA.aroundStalkMap (vanishingRetract Obd) L.1) =
    (sg.map (HA.aroundStalkMap U K.1) ≫ sg.map (VA.aroundPreimage i Obd.openModule K.1 ≫
      HA.aroundStalkMap (vanishingRetract Obd) (i ⁻¹' K.1))) ≫
      sg.map (HA.aroundRes (VA.vanishingOpen Obd ∅) jk)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  dsimp only [i]
  simp only [Category.assoc]
  rw [← Category.assoc, HA.aroundRes_stalkMap, Category.assoc,
    ← Category.assoc (HA.aroundRes _ st), aroundPreimage_res, Category.assoc,
    ← Category.assoc (HA.aroundRes Obd.openModule _), HA.aroundRes_comp, HA.aroundRes_stalkMap]

open VA

theorem sections_factor
    (j : HA.KArrow (HA.degreeZero (virtualRel (dA A) R h))
      (orientationComplex Obd (dA A).boundary))
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (moduleKComplex (boundarySections A R Obd)))
    (hjb : ∀ K : KSet X, zerothMap jb K =
      HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
        HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
        (pre A Obd.openModule K.1).symm.toModuleIso.hom) :
    HA.KArrow.comp (zeroKMap (bdMapK A R h)) (pushArrow (GA.boundaryInclusion A) j) =
      jb.comp (sectionsMap A R Obd) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  let S := (bdK A K).1
  let r := VA.aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1
  let t := HA.aroundStalkMap (vanishingRetract Obd) S
  have hi : HA.aroundStalkMap (vanishingIncl Obd ∅) S ≫ t = 𝟙 _ := by
    have inv : vanishingIncl Obd ∅ ≫ vanishingRetract Obd = 𝟙 _ := by
      apply NatTrans.ext
      funext U
      rfl
    unfold t
    rw [← HA.aroundStalkMap_comp, inv, HA.aroundStalkMap_id]
  have hr : (pre A Obd.openModule K.1).symm.toModuleIso.hom ≫ r = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (pre A Obd.openModule K.1).apply_symm_apply x
  have hf : HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) =
      zerothMap jb K ≫ r ≫ t := by
    rw [hjb]
    simp only [Category.assoc]
    rw [← Category.assoc _ r t, hr]
    erw [Category.id_comp, hi, Category.comp_id]
  let sg := CochainComplex.singleFunctor (ModuleCat.{0} R) 0
  change sg.map (HomologicalComplex.homologyMap (bdIso A R h K).hom 0) ≫ j.app (bdK A K) =
    jb.app K ≫ sg.map (r ≫ t)
  rw [PairConnect.app_eq_single j, PairConnect.app_eq_single jb]
  exact (sg.map_comp _ _).symm.trans ((congrArg sg.map hf).trans (sg.map_comp _ _))

theorem projection_coeff (φ : VA.VirtualCone A R h)
    (j : HA.KArrow (HA.degreeZero (virtualRel (dA A) R h))
      (orientationComplex Obd (dA A).boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (moduleKComplex (boundarySections A R Obd)))
    (hjb : ∀ K : KSet X, zerothMap jb K =
      HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
        HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
        (pre A Obd.openModule K.1).symm.toModuleIso.hom)
    (hr : ∀ (K : KSet X) (z : ((virtualAbs A R h).obj K).homology 0),
      zerothMap jb K (HomologicalComplex.homologyMap (virtualProjection A R h φ K) 0 z) =
      (orientationShortComplex A R O hb Obd e he eb heb).v.app (op K) (zerothMap ja K z)) :
    HA.KArrow.comp (zeroKMap (projection A R h φ)) (pushArrow (GA.boundaryInclusion A) j) =
      ja.comp (coeffMap A R O hb Obd e he eb heb) := by
  let f := Connect.projArrow A R h φ
  let g := bdMapK A R h
  let c := (orientationShortComplex A R O hb Obd e he eb heb).v
  have h1 := PairConnect.comp_identification f c ja jb hr
  have h2 := sections_factor A R h Obd j jb hjb
  refine HA.KArrow.ext _ _ fun K => ?_
  have e1 : (zeroKMap f).app K ≫ jb.app K = ja.app K ≫ (moduleKArrow c).app K :=
    congrArg (fun a => a.app K) h1
  have e2 : (zeroKMap g).app K ≫ (pushArrow (GA.boundaryInclusion A) j).app K =
      jb.app K ≫ (sectionsMap A R Obd).app K := congrArg (fun a => a.app K) h2
  have e3 : (zeroKMap (projection A R h φ)).app K =
      (zeroKMap f).app K ≫ (zeroKMap g).app K := by
    let sg := CochainComplex.singleFunctor (ModuleCat.{0} R) 0
    exact (congrArg sg.map (HomologicalComplex.homologyMap_comp (f.app K) (g.app K) 0)).trans
      (sg.map_comp _ _)
  change (zeroKMap (projection A R h φ)).app K ≫ (pushArrow (GA.boundaryInclusion A) j).app K =
    ja.app K ≫ (moduleKArrow c).app K ≫ (sectionsMap A R Obd).app K
  rw [e3, Category.assoc, e2, ← Category.assoc, e1, Category.assoc]

end ImplicitAtlas.Full.SA.LiftedBoundary
