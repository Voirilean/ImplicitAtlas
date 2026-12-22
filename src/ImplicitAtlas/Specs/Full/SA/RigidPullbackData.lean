import ImplicitAtlas.Specs.Full.SA.FacePullback
import ImplicitAtlas.Specs.Full.SA.RigidCechComplexes
import ImplicitAtlas.Impl.Full.SA.RigidCechComplexes.Support

/-! Pardon A.9.4, pp. 130–131. Restriction maps over the inverse image cover. -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {R : Type} [CommRing R] {X Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def rigidIndexMap (f : C(X,Y)) : RigidIndex X → RigidIndex Y := fun x => f x

def imageLabels (f : C(X,Y)) (S : Finset (RigidIndex X)) : Finset (RigidIndex Y) :=
  S.image (rigidIndexMap f)

theorem imageLabels_mono (f : C(X,Y)) {S T : Finset (RigidIndex X)} (h : S ⊆ T) :
    imageLabels f S ⊆ imageLabels f T :=
  Finset.image_subset_image h

def inverseOpen (f : C(X,Y)) (U : Opens Y) : Opens X :=
  ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage f.continuous⟩

def inverseOpenFunctor (f : C(X,Y)) : Opens Y ⥤ Opens X where
  obj := inverseOpen f
  map i := homOfLE (fun _ hx => (leOfHom i) hx)

def pushforward (f : C(X,Y)) (F : OpenPresheaf R X) : OpenPresheaf R Y :=
  (inverseOpenFunctor f).op ⋙ F

theorem pushforward_obj (f : C(X,Y)) (F : OpenPresheaf R X) (U : Opens Y) :
    (pushforward f F).obj (op U) =
      F.obj (op ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage f.continuous⟩) := rfl

variable (f : C(X,Y))
theorem rigidOpenFace_inverse (V : RigidCover Y) (S : Finset (RigidIndex X)) :
    rigidOpenFace (rigidPull f V) S = inverseOpen f (rigidOpenFace V (imageLabels f S)) :=
  SetLike.coe_injective (@rigidOpenFace_pull X Y _ _ (inferInstanceAs (DecidableEq (RigidIndex Y))) f V S)

section Open
variable (F : OpenPresheaf R X)

def sheafPullDatum (V : RigidCover Y) :
    PullDatum (rigidIndexMap f) (sheafSystem F (rigidPull f V)) (sheafSystem (pushforward f F) V) where
  app S := openRestrictZero F (rigidOpenFace_inverse f V S).le
  naturality S T h := by
    change openRestrictZero F (U := inverseOpen f (rigidOpenFace V (imageLabels f S)))
        (V := inverseOpen f (rigidOpenFace V (imageLabels f T)))
        (fun _ hx => rigidOpenFace_antitone V (imageLabels_mono f h) hx) ≫
        openRestrictZero F (rigidOpenFace_inverse f V T).le =
      openRestrictZero F (rigidOpenFace_inverse f V S).le ≫
        openRestrictZero F (rigidOpenFace_antitone (rigidPull f V) h)
    rw [openRestrictZero_comp, openRestrictZero_comp]

theorem sheafPull_refine {V W : RigidCover Y} (h : V ≤ W) :
    (sheafRefine (pushforward f F) h).total ≫ (sheafPullDatum f F W).pullback =
    (sheafPullDatum f F V).pullback ≫ (sheafRefine F (rigidPull_mono f h)).total := by
  apply PullDatum.pullback_natural
  intro S
  change openRestrictZero F (rigidOpenFace_inverse f V S).le ≫
      openRestrictZero F (rigidOpenFace_refine (rigidPull_mono f h) S) =
    openRestrictZero F (U := inverseOpen f (rigidOpenFace V (imageLabels f S)))
      (V := inverseOpen f (rigidOpenFace W (imageLabels f S)))
      (fun _ hx => rigidOpenFace_refine h (imageLabels f S) hx) ≫
    openRestrictZero F (rigidOpenFace_inverse f W S).le
  rw [openRestrictZero_comp, openRestrictZero_comp]

def sheafCechPull : sheafCech (pushforward f F) ⟶ sheafCech F :=
  colimit.desc (sheafCechFunctor (pushforward f F))
    { pt := sheafCech F
      ι := { app := fun V => (sheafPullDatum f F V).pullback ≫ sheafCechIn F (rigidPull f V)
             naturality := by
               intro V W i
               change (sheafRefine (pushforward f F) (leOfHom i)).total ≫
                   (sheafPullDatum f F W).pullback ≫ sheafCechIn F (rigidPull f W) =
                 ((sheafPullDatum f F V).pullback ≫ sheafCechIn F (rigidPull f V)) ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, sheafPull_refine, Category.assoc,
                 sheafCechIn_refine] } }

theorem sheafCechPull_ι (V : RigidCover Y) :
    sheafCechIn (pushforward f F) V ≫ sheafCechPull f F =
      (sheafPullDatum f F V).pullback ≫ sheafCechIn F (rigidPull f V) :=
  colimit.ι_desc _ _
end Open

section Compact
variable [CompactSpace X] [T2Space Y]

def inverseCompact (K : KSet Y) : KSet X :=
  ⟨f ⁻¹' K.1, (K.2.isClosed.preimage f.continuous).isCompact⟩

variable (F : KPresheaf X)

def kPush : KPresheaf Y where
  obj K := F.obj (inverseCompact f K)
  res K L h := F.res (inverseCompact f K) (inverseCompact f L) (Set.preimage_mono h)
  res_id _ := F.res_id _
  res_comp _ _ _ _ _ := F.res_comp _ _ _ _ _

theorem kPush_obj (K : KSet Y) :
    (kPush f F).obj K = F.obj ⟨f ⁻¹' K.1, (K.2.isClosed.preimage f.continuous).isCompact⟩ := rfl

variable [CompactSpace Y]
theorem rigidFace_inverse_le (V : RigidCover Y) (S : Finset (RigidIndex X)) :
    rigidFace (rigidPull f V) S ≤ inverseCompact f (rigidFace V (imageLabels f S)) :=
  @rigidCompactFace_pull_subset X Y _ _ (inferInstanceAs (DecidableEq (RigidIndex Y))) f V S

def kPullDatum (V : RigidCover Y) :
    PullDatum (rigidIndexMap f) (kSystem F (rigidPull f V)) (kSystem (kPush f F) V) where
  app S := F.res _ _ (rigidFace_inverse_le f V S)
  naturality S T h := by
    dsimp only [kSystem, kPush]
    rw [F.res_comp, F.res_comp]

theorem kPull_refine {V W : RigidCover Y} (h : V ≤ W) :
    (kRefine (kPush f F) h).total ≫ (kPullDatum f F W).pullback =
    (kPullDatum f F V).pullback ≫ (kRefine F (rigidPull_mono f h)).total := by
  apply PullDatum.pullback_natural
  intro S
  dsimp only [kPullDatum, kRefine, kPush]
  rw [F.res_comp, F.res_comp]

def kCechPull : kCech (kPush f F) ⟶ kCech F :=
  colimit.desc (kCechFunctor (kPush f F))
    { pt := kCech F
      ι := { app := fun V => (kPullDatum f F V).pullback ≫ kCechIn F (rigidPull f V)
             naturality := by
               intro V W i
               change (kRefine (kPush f F) (leOfHom i)).total ≫
                   (kPullDatum f F W).pullback ≫ kCechIn F (rigidPull f W) =
                 ((kPullDatum f F V).pullback ≫ kCechIn F (rigidPull f V)) ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, kPull_refine, Category.assoc,
                 kCechIn_refine] } }

theorem kCechPull_ι (V : RigidCover Y) :
    kCechIn (kPush f F) V ≫ kCechPull f F =
      (kPullDatum f F V).pullback ≫ kCechIn F (rigidPull f V) :=
  colimit.ι_desc _ _
end Compact


/-- Equality of the coefficient map over the identity with the canonical transport. -/
def PullDatum.IsIdentity {I : Type} [LinearOrder I] {A : FaceSystem R I}
    (D : PullDatum id A A) : Prop :=
  ∀ S, D.app S = eqToHom (congrArg A.obj (show S.image id = S from Finset.image_id))

/-- The coefficient square for the image of a simplex under a composite. -/
def PullDatum.IsComposite {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]
    {a : I → J} {b : J → L} {A : FaceSystem R I} {B : FaceSystem R J} {C : FaceSystem R L}
    (D : PullDatum a A B) (E : PullDatum b B C) (H : PullDatum (b ∘ a) A C) : Prop :=
  ∀ S, E.app (S.image a) ≫ D.app S =
    eqToHom (congrArg C.obj (show (S.image a).image b = S.image (b ∘ a) from Finset.image_image)) ≫ H.app S

section Proper
variable [T2Space X] [T2Space Y] (hf : IsProperMap f) (F : OpenPresheaf R X)

def supportInverse (hf : IsProperMap f) (K : KSet Y) : KSet X :=
  ⟨f ⁻¹' K.1, hf.isCompact_preimage K.2⟩

def supportPull (K : KSet Y) :
    supportCech (pushforward f F) K ⟶ supportCech F (supportInverse f hf K) :=
  sheafCechPull f (Support.presheaf F (supportInverse f hf K))

theorem supportPull_ι (K : KSet Y) (V : RigidCover Y) :
    supportCechIn (pushforward f F) K V ≫ supportPull f hf F K =
      (sheafPullDatum f (Support.presheaf F (supportInverse f hf K)) V).pullback ≫
        supportCechIn F (supportInverse f hf K) (rigidPull f V) :=
  sheafCechPull_ι f (Support.presheaf F (supportInverse f hf K)) V


end Proper
end ImplicitAtlas.Full.SA
end
