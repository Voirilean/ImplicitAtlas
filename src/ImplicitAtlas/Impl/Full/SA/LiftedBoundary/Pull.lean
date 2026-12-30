import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Thick
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Cech

/-! Naturality of the rigid Čech augmentation and coefficient maps for a change of space. -/
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open RigidCech HA.CompactCech

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

def pushArrow (f : C(Y,X)) {F G : HA.KComplex R Y} (u : HA.KArrow F G) :
    HA.KArrow (RigidCech.kPush f F) (RigidCech.kPush f G) where
  app K := u.app (inverseCompact f K)
  naturality K L h := u.naturality _ _ (fun y hy => h hy)

theorem pull_augment (f : C(Y,X)) (F : HA.KComplex R Y) :
    kAug (RigidCech.kPush f F) ≫ RigidCech.kCechPull f F = kAug F := by
  let V := (RigidCover.whole : RigidCover X)
  have aux : kAugV (RigidCech.kPush f F) V ≫ (RigidCech.kPullDatum f F V).pullback =
      kAugV F (rigidPull f V) := by
    unfold kAugV
    apply augment_pullback
    intro S
    exact F.res_comp _ _ _ _ _
  change (kAugV (RigidCech.kPush f F) V ≫ RigidCech.kCechIn _ V) ≫ RigidCech.kCechPull f F = _
  rw [Category.assoc, RigidCech.kCechPull_ι, ← Category.assoc, aux, kAugV_in]

theorem pull_natural (f : C(Y,X)) {F G : HA.KComplex R Y} (u : HA.KArrow F G) :
    kMap (pushArrow f u) ≫ RigidCech.kCechPull f G = RigidCech.kCechPull f F ≫ kMap u := by
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn (RigidCech.kPush f F) V ≫ kMap (pushArrow f u) ≫ RigidCech.kCechPull f G =
    RigidCech.kCechIn (RigidCech.kPush f F) V ≫ RigidCech.kCechPull f F ≫ kMap u
  rw [← Category.assoc, kCechIn_kMap, Category.assoc, RigidCech.kCechPull_ι,
    ← Category.assoc (RigidCech.kCechIn _ V), RigidCech.kCechPull_ι, Category.assoc, kCechIn_kMap,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply PullDatum.pullback_natural
  intro S
  exact u.naturality _ _ (RigidCech.rigidFace_inverse_le f V S)

abbrev T (F : HA.KComplex R X) := RigidCech.kCech (truncKComplex F)

def eta (F : HA.KComplex R X) : F.obj (globalK X) ⟶ T F :=
  kAug F ≫ kMap (truncArrow F)

theorem eta_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) :
    u.app (globalK X) ≫ eta G = eta F ≫ kMap (truncKMap u) := by
  unfold eta
  rw [← Category.assoc, ← kAug_natural, Category.assoc, Category.assoc,
    kMap_comp_eq, kMap_comp_eq, PairConnect.comp_truncArrow]

theorem eta_pull (f : C(Y,X)) (F : HA.KComplex R Y) :
    eta (RigidCech.kPush f F) ≫ RigidCech.kCechPull f (truncKComplex F) = eta F := by
  change (kAug (RigidCech.kPush f F) ≫ kMap (pushArrow f (truncArrow F))) ≫
      RigidCech.kCechPull f (truncKComplex F) = kAug F ≫ kMap (truncArrow F)
  rw [Category.assoc, pull_natural, ← Category.assoc, pull_augment]


/-- A restriction of compact coefficients on a closed inclusion induces the
expected composite on rigid Čech cochains, with equality already before homology. -/
theorem restriction_pull {F : HA.CompactModule R X} (p : DR.ClosedPair F)
    [CompactSpace ↥p.Y] {G : HA.CompactModule R ↥p.Y}
    (θ : p.source.Hom G)
    (u : HA.KArrow (RigidCech.singleK F) (RigidCech.kPush p.incl (RigidCech.singleK G)))
    (h : ∀ (K : KSet X) (L : KSet ↥p.Y) (e : DR.subspaceMap p.Y L ≤ K),
      (RigidCech.singleK F).res K (DR.subspaceMap p.Y L) e ≫ (singleMap θ).app L =
      u.app K ≫ (RigidCech.singleK G).res (inverseCompact p.incl K) L
        (fun y hy => e (show y.val ∈ (DR.subspaceMap p.Y L).1 from ⟨y, hy, rfl⟩))) :
    DR.closedRestriction p ≫ kMap (singleMap θ) =
      kMap u ≫ RigidCech.kCechPull p.incl (RigidCech.singleK G) := by
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn (RigidCech.singleK F) V ≫ DR.closedRestriction p ≫ kMap (singleMap θ) =
    RigidCech.kCechIn (RigidCech.singleK F) V ≫ kMap u ≫ RigidCech.kCechPull p.incl (RigidCech.singleK G)
  rw [← Category.assoc, DR.closedRestriction_ι, Category.assoc, kCechIn_kMap,
    ← Category.assoc (RigidCech.kCechIn _ V), kCechIn_kMap, Category.assoc, RigidCech.kCechPull_ι,
    ← Category.assoc, ← Category.assoc]
  symm
  congr 1
  apply PullDatum.pullback_natural
  intro S
  exact h _ _ (DR.traceFace p V S)


theorem trunc_composite_zero {F G H : HA.KComplex R X}
    (u : HA.KArrow F G) (v : HA.KArrow G H) (h : ∀ K, u.app K ≫ v.app K = 0) :
    kMap (truncKMap u) ≫ kMap (truncKMap v) = 0 := by
  rw [kMap_comp_eq]
  let w := (truncKMap u).comp (truncKMap v)
  have hw : ∀ K, w.app K = 0 := fun K => truncGEMap_comp_eq_zero _ _ (h K) 0
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn _ V ≫ kMap w = RigidCech.kCechIn _ V ≫ 0
  rw [kCechIn_kMap, comp_zero]
  have ht : (faceMap w (rigidFaces V) (rigidFaces_antitone V)).total = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (faceMap w (rigidFaces V) (rigidFaces_antitone V)).totalMap n x = 0
    refine DFinsupp.ext fun q => funext fun S => ?_
    rw [faceT_apply, hw]
    rfl
  rw [ht, zero_comp]

end ImplicitAtlas.Full.SA.LiftedBoundary
