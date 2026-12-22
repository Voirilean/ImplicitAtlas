import ImplicitAtlas.Specs.Full.SA.RigidCechPullback

/-! Pardon A.9.4. Characterizing the three pullbacks by the maps on covers. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (F : OpenPresheaf R X)

/-- The ordinary pullback is the only cochain map with the given action on covers. -/
theorem sheafCechPull_unique (u : sheafCech (pushforward f F) ⟶ sheafCech F)
    (h : ∀ V, sheafCechIn (pushforward f F) V ≫ u =
      (sheafPullDatum f F V).pullback ≫ sheafCechIn F (rigidPull f V)) :
    u = sheafCechPull f F :=
  colimit.hom_ext fun V => (h V).trans (sheafCechPull_ι f F V).symm

/-- A morphism of coefficients commutes with signed pullback before descent. -/
theorem sheafPull_coeff {G : OpenPresheaf R X} (α : F ⟶ G) (V : RigidCover Y) :
    (sheafSystemMap (CategoryTheory.whiskerLeft (inverseOpenFunctor f).op α) V).total ≫
      (sheafPullDatum f G V).pullback =
    (sheafPullDatum f F V).pullback ≫ (sheafSystemMap α (rigidPull f V)).total := by
  apply PullDatum.pullback_natural
  intro S
  exact (openZeroMap α).naturality (homOfLE (rigidOpenFace_inverse f V S).le).op

/-- The cover formula at every compact support already characterizes the map
on the double direct limit. -/
theorem compactSupportPull_unique_cover [T2Space X] [T2Space Y] (hf : IsProperMap f)
    (u : compactSupportCech (pushforward f F) ⟶ compactSupportCech F)
    (h : ∀ K V, supportCechIn (pushforward f F) K V ≫ compactSupportCechIn (pushforward f F) K ≫ u =
      (sheafPullDatum f (Support.presheaf F (supportInverse f hf K)) V).pullback ≫
        supportCechIn F (supportInverse f hf K) (rigidPull f V) ≫
        compactSupportCechIn F (supportInverse f hf K)) :
    u = compactSupportPull f hf F := by
  refine colimit.hom_ext fun K => ?_
  refine colimit.hom_ext fun V => ?_
  exact (h K V).trans (compactSupportPull_cover f hf F K V).symm

/-- The compact-face formula on covers determines the morphism of complexes. -/
theorem kCechPull_unique [CompactSpace X] [CompactSpace Y] [T2Space Y]
    (A : KPresheaf X) (u : kCech (kPush f A) ⟶ kCech A)
    (h : ∀ V, kCechIn (kPush f A) V ≫ u =
      (kPullDatum f A V).pullback ≫ kCechIn A (rigidPull f V)) :
    u = kCechPull f A :=
  colimit.hom_ext fun V => (h V).trans (kCechPull_ι f A V).symm

end ImplicitAtlas.Full.SA
end
