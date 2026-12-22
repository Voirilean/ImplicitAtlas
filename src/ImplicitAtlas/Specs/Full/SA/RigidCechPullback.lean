import ImplicitAtlas.Specs.Full.SA.RigidProperPullback
import ImplicitAtlas.Impl.Full.SA.PullTotalComp
import ImplicitAtlas.Impl.Full.SA.PullOpenComposition
import ImplicitAtlas.Impl.Full.SA.PullCompactComposition

/-!
# Contravariant functoriality of rigid Čech pullback

Pardon, Definition A.9.4 (i)–(iii). The coefficient squares are checked on open
intersections and intersections of closures separately. The signed maps on
the cover complexes descend along refinement. Properness allows a second
descent along the compact supports.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

section Open

/-- On ordinary cochains the identity preserves every cover summand. -/
theorem sheafCechPull_id (F : OpenPresheaf R X) :
    sheafCechPull (ContinuousMap.id X) F = 𝟙 (sheafCech F) := by
  refine colimit.hom_ext fun V => ?_
  refine (sheafCechPull_ι (ContinuousMap.id X) F V).trans ?_
  have h := PullDatum.pullback_identity _ (sheafPull_identity F V)
  rw [h]
  exact (Category.id_comp (sheafCechIn F V)).trans (Category.comp_id _).symm

/-- Contravariant composition on the direct limit over rigid covers. -/
theorem sheafCechPull_comp (f : C(X,Y)) (g : C(Y,Z)) (F : OpenPresheaf R X) :
    sheafCechPull g (pushforward f F) ≫ sheafCechPull f F =
      sheafCechPull (g.comp f) F := by
  refine colimit.hom_ext fun V => ?_
  change sheafCechIn (pushforward g (pushforward f F)) V ≫
    (sheafCechPull g (pushforward f F) ≫ sheafCechPull f F) =
    sheafCechIn (pushforward (g.comp f) F) V ≫ sheafCechPull (g.comp f) F
  rw [← Category.assoc, sheafCechPull_ι, Category.assoc, sheafCechPull_ι,
    ← Category.assoc, sheafCechPull_ι]
  exact congrArg (· ≫ sheafCechIn F (rigidPull (g.comp f) V))
    (PullDatum.pullback_composite _ _ _ (sheafPull_composite f g F V))

end Open

section Compact
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z]

theorem kCechPull_id [T2Space X] (F : KPresheaf X) :
    kCechPull (ContinuousMap.id X) F = 𝟙 (kCech F) := by
  refine colimit.hom_ext fun V => ?_
  refine (kCechPull_ι (ContinuousMap.id X) F V).trans ?_
  have h := PullDatum.pullback_identity _ (kPull_identity F V)
  rw [h]
  exact (Category.id_comp (kCechIn F V)).trans (Category.comp_id _).symm

/-- For compact faces only inclusion into the inverse image is used. -/
theorem kCechPull_comp [T2Space Y] [T2Space Z] (f : C(X,Y)) (g : C(Y,Z)) (F : KPresheaf X) :
    kCechPull g (kPush f F) ≫ kCechPull f F = kCechPull (g.comp f) F := by
  refine colimit.hom_ext fun V => ?_
  change kCechIn (kPush g (kPush f F)) V ≫
    (kCechPull g (kPush f F) ≫ kCechPull f F) =
    kCechIn (kPush (g.comp f) F) V ≫ kCechPull (g.comp f) F
  rw [← Category.assoc, kCechPull_ι, Category.assoc, kCechPull_ι,
    ← Category.assoc, kCechPull_ι]
  exact congrArg (· ≫ kCechIn F (rigidPull (g.comp f) V))
    (PullDatum.pullback_composite _ _ _ (kPull_composite f g F V))

end Compact

section Proper

variable [T2Space X] [T2Space Y] [T2Space Z]

theorem supportPull_id (F : OpenPresheaf R X) (K : KSet X) :
    supportPull (ContinuousMap.id X) isProperMap_id F K = 𝟙 (supportCech F K) :=
  sheafCechPull_id (Support.presheaf F K)

theorem supportPull_comp (f : C(X,Y)) (g : C(Y,Z)) (hf : IsProperMap f)
    (hg : IsProperMap g) (F : OpenPresheaf R X) (K : KSet Z) :
    supportPull g hg (pushforward f F) K ≫ supportPull f hf F (supportInverse g hg K) =
      supportPull (g.comp f) (hf.comp hg) F K :=
  sheafCechPull_comp f g (Support.presheaf F (supportInverse (g.comp f) (hf.comp hg) K))

theorem compactSupportPull_id (F : OpenPresheaf R X) :
    compactSupportPull (ContinuousMap.id X) isProperMap_id F = 𝟙 (compactSupportCech F) := by
  refine colimit.hom_ext fun K => ?_
  refine (compactSupportPull_ι (ContinuousMap.id X) isProperMap_id F K).trans ?_
  rw [supportPull_id]
  exact (Category.id_comp (compactSupportCechIn F K)).trans (Category.comp_id _).symm

/-- Pullback of compactly supported cochains is contravariantly functorial
for proper maps. The compact support on X is the iterated inverse image. -/
theorem compactSupportPull_comp (f : C(X,Y)) (g : C(Y,Z)) (hf : IsProperMap f)
    (hg : IsProperMap g) (F : OpenPresheaf R X) :
    compactSupportPull g hg (pushforward f F) ≫ compactSupportPull f hf F =
      compactSupportPull (g.comp f) (hf.comp hg) F := by
  refine colimit.hom_ext fun K => ?_
  change compactSupportCechIn (pushforward g (pushforward f F)) K ≫
    (compactSupportPull g hg (pushforward f F) ≫ compactSupportPull f hf F) =
    compactSupportCechIn (pushforward (g.comp f) F) K ≫
      compactSupportPull (g.comp f) (hf.comp hg) F
  rw [← Category.assoc, compactSupportPull_ι, Category.assoc, compactSupportPull_ι,
    ← Category.assoc, compactSupportPull_ι, supportPull_comp]
  rfl

end Proper
end ImplicitAtlas.Full.SA
end
