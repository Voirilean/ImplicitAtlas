import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Pull
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Bridge
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Relative

/-! Compare a diagram of coefficient morphisms with its image on good truncations. -/
open CategoryTheory
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000
open HA.CompactCech

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

def comparisonMap (f : C(Y,X)) {F : HA.KComplex R X} {G : HA.KComplex R Y}
    (u : HA.KArrow F (RigidCech.kPush f G)) : T F ⟶ T G :=
  kMap (truncKMap u) ≫ RigidCech.kCechPull f (truncKComplex G)

theorem comparison_aug (f : C(Y,X)) {F : HA.KComplex R X} {G : HA.KComplex R Y}
    (u : HA.KArrow F (RigidCech.kPush f G)) :
    u.app (globalK X) ≫ eta G = eta F ≫ comparisonMap f u := by
  unfold comparisonMap
  rw [← Category.assoc, ← eta_natural, Category.assoc, eta_pull]

theorem comparison_coeff (f : C(Y,X)) {F S : HA.KComplex R X} {G B : HA.KComplex R Y}
    (u : HA.KArrow F (RigidCech.kPush f G)) (v : HA.KArrow S (RigidCech.kPush f B))
    (i : HA.KArrow (HA.degreeZero F) S) (j : HA.KArrow (HA.degreeZero G) B)
    (hi : IsIso (kMap i)) (h : (zeroKMap u).comp (pushArrow f j) = i.comp v)
    (l : RigidCech.kCech S ⟶ T F) (k : RigidCech.kCech B ⟶ T G)
    (hl : kMap i ≫ l = kMap (zeroArrow F)) (hk : kMap j ≫ k = kMap (zeroArrow G)) :
    (kMap v ≫ RigidCech.kCechPull f B) ≫ k = l ≫ comparisonMap f u := by
  have e : kMap (zeroKMap u) ≫ kMap (pushArrow f j) = kMap i ≫ kMap v := by
    rw [kMap_comp_eq, kMap_comp_eq, h]
  apply (cancel_epi (kMap i)).mp
  simp only [Category.assoc]
  rw [← Category.assoc, ← e, Category.assoc, ← Category.assoc (kMap (pushArrow f j)),
    pull_natural, Category.assoc, hk,
    ← pull_natural, ← Category.assoc, ← Category.assoc (kMap i), hl]
  have hc : kMap (zeroKMap u) ≫ kMap (pushArrow f (zeroArrow G)) =
      kMap (zeroArrow F) ≫ kMap (truncKMap u) := by
    rw [kMap_comp_eq, kMap_comp_eq]
    exact congrArg kMap (PairConnect.comp_zeroArrow u)

  unfold comparisonMap
  rw [hc, Category.assoc]

theorem comparison_left {F G S B : HA.KComplex R X}
    (u : HA.KArrow F G) (v : HA.KArrow S B)
    (i : HA.KArrow (HA.degreeZero F) S) (j : HA.KArrow (HA.degreeZero G) B)
    (h : (zeroKMap u).comp j = i.comp v)
    (l : RigidCech.kCech B ⟶ T G) (hl : kMap j ≫ l = kMap (zeroArrow G)) :
    kMap i ≫ kMap v ≫ l = kMap (zeroArrow F) ≫ kMap (truncKMap u) := by
  rw [← Category.assoc, kMap_comp_eq, ← h, ← kMap_comp_eq, Category.assoc, hl,
    kMap_comp_eq, kMap_comp_eq, PairConnect.comp_zeroArrow]

variable {D U V M N : DR.Cochains R}

theorem fiber_compatibility (r : U ⟶ V) (p : M ⟶ N) (a : U ⟶ M) (b : V ⟶ N)
    (h : r ≫ b = a ≫ p) (s : D ⟶ U) (hs : s ≫ r = 0)
    {C E : DR.Cochains R} (i : C ⟶ D) (j : C ⟶ E) (t : E ⟶ M) (ht : t ≫ p = 0)
    (e : i ≫ s ≫ a = j ≫ t) :
    i ≫ toFiber r s hs ≫ DR.fiberMap r p a b h = j ≫ toFiber p t ht := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (congrArg (fun k : C ⟶ M => k.f n x) e) (map_zero (b.f (n-1)).hom)

theorem fiber_first (r : U ⟶ V) (s : D ⟶ U) (hs : s ≫ r = 0) :
    toFiber r s hs ≫ DR.fiberProj r = s := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem quasi_iso (u : U ⟶ V) [IsIso u] : HA.isQuasiIso u :=
  fun q => ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap u q)

theorem empty_coeff (O : GA.OrientationSystem X R) :
    kMap (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset ∅)))) =
      𝟙 (DR.compactCech (VA.orientationSections O ∅)) := by
  have e : VA.coeffInclusion O (Set.empty_subset ∅) = 𝟙 (VA.vanishingOpen O ∅).diagram := by
    apply NatTrans.ext
    funext U
    rfl
  rw [e, HA.alphaToCompactMap_id]
  refine Eq.trans ?_ (kMap_id_eq (F := RigidCech.singleK (VA.orientationSections O ∅)))
  apply congrArg kMap
  refine HA.KArrow.ext _ _ fun K => ?_
  exact (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id _

end ImplicitAtlas.Full.SA.LiftedBoundary
