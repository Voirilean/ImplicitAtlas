import ImplicitAtlas.Specs.Full.SA.RigidCechPullback
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves

/-! Pardon A.9.1–4. General coefficients, finite-cover comparison, and pullbacks.
The comparison assertions below are propositions, not hypotheses on the input data. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA.RigidCech

variable {R : Type} [CommRing R]

section General
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (F : HA.KComplex R X)

/-- Restrict the complex to the compact faces of a rigid cover. -/
def kSystem (V : RigidCover X) : FaceSystem R (RigidIndex X) where
  obj S := F.obj (rigidFace V S)
  map S T h := F.res (rigidFace V S) (rigidFace V T) (rigidCompactFace_antitone V h)
  map_id S := F.res_id (rigidFace V S)
  map_comp S T U h g := F.res_comp (rigidFace V S) (rigidFace V T) (rigidFace V U)
    (rigidCompactFace_antitone V h)
    (rigidCompactFace_antitone V g)

theorem kSystem_obj (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (kSystem F V).obj S = F.obj (rigidFace V S) := rfl

/-- Refinement acts on each face by the restriction of the K-presheaf. -/
def kRefine {V W : RigidCover X} (h : V ≤ W) :
    FaceSystem.Hom (kSystem F V) (kSystem F W) where
  app S := F.res (rigidFace V S) (rigidFace W S) (rigidCompactFace_refine h S)
  naturality S T g := by
    dsimp only [kSystem]
    rw [F.res_comp, F.res_comp]

omit [TopologicalSpace X] [CompactSpace X] in
private theorem hom_ext {A B : FaceSystem R (RigidIndex X)} (u v : FaceSystem.Hom A B)
    (h : ∀ S, u.app S = v.app S) : u = v := by
  cases u
  cases v
  congr 1
  exact funext h

theorem kRefine_id (V : RigidCover X) :
    kRefine F (le_refl V) = FaceSystem.Hom.id (kSystem F V) :=
  hom_ext _ _ fun S => F.res_id (rigidFace V S)

theorem kRefine_comp {V W Y : RigidCover X} (h : V ≤ W) (g : W ≤ Y) :
    kRefine F (h.trans g) = (kRefine F h).comp (kRefine F g) :=
  hom_ext _ _ fun S => (F.res_comp (rigidFace V S) (rigidFace W S) (rigidFace Y S)
    (rigidCompactFace_refine h S) (rigidCompactFace_refine g S)).symm

/-- The directed diagram of total complexes in (A.9.2). -/
def kCechFunctor : RigidCover X ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj V := (kSystem F V).total
  map f := (kRefine F (leOfHom f)).total
  map_id V := by
    change (kRefine F (le_refl V)).total = _
    rw [kRefine_id, FaceSystem.Hom.total_id]
  map_comp f g := by
    change (kRefine F ((leOfHom f).trans (leOfHom g))).total = _
    rw [kRefine_comp, FaceSystem.Hom.total_comp]

/-- Direct limit over covers, taken in cochain complexes. -/
def kCech : CochainComplex (ModuleCat.{0} R) ℤ := colimit (kCechFunctor F)

/-- The structure cochain map from the total complex of one cover. -/
def kCechIn (V : RigidCover X) : (kSystem F V).total ⟶ kCech F :=
  colimit.ι (kCechFunctor F) V

theorem kCechIn_refine {V W : RigidCover X} (h : V ≤ W) :
    (kRefine F h).total ≫ kCechIn F W = kCechIn F V :=
  colimit.w (kCechFunctor F) (homOfLE h)


/-- Regard a compact module presheaf as a complex in degree zero (A.9.3). -/
def singleK (F : HA.CompactModule R X) : HA.KComplex R X where
  obj K := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj (F.obj K)
  res K L h := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (F.res K L h)
  res_id K := by dsimp only; rw [show F.res K K _ = 𝟙 _ from F.res_id K, CategoryTheory.Functor.map_id]
  res_comp K L M h g := by rw [← Functor.map_comp, F.res_comp]

end General

section Along
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space Y] (f : C(X,Y))
variable (F : HA.KComplex R X)

def kPush : HA.KComplex R Y where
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

end Along
/-- Restriction between equal compact sets is the canonical transport. -/
theorem kRes_eq_eqToHom {X : Type} [TopologicalSpace X] (F : HA.KComplex R X) {K L : KSet X}
    (hK : K = L) (h : L.1 ⊆ K.1) : F.res K L h = eqToHom (congrArg F.obj hK) := by
  subst hK
  simp [F.res_id]

/-- A restriction whose source is transported along an equality of compact sets. -/
theorem kRes_cast {X : Type} [TopologicalSpace X] (F : HA.KComplex R X) {K K' : KSet X}
    (L : KSet X) (hK : K = K') (h : L.1 ⊆ K.1) (h' : L.1 ⊆ K'.1) :
    F.res K L h = eqToHom (congrArg F.obj hK) ≫ F.res K' L h' := by
  subst hK
  simp

section Identity

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Over the identity, the coefficient maps of `kPullDatum` are the canonical transports
(`PullDatum.IsIdentity`): only the finite-set equality `Finset.image id S = S` is used. -/
theorem kPull_identity (F : HA.KComplex R X) (V : RigidCover X) :
    PullDatum.IsIdentity (kPullDatum (ContinuousMap.id X) F V) := by
  intro S
  have himg : imageLabels (ContinuousMap.id X) S = S := Finset.image_id
  have hK : inverseCompact (ContinuousMap.id X)
        (rigidFace V (imageLabels (ContinuousMap.id X) S)) =
      rigidFace (rigidPull (ContinuousMap.id X) V) S := by
    rw [himg]
    rfl
  exact kRes_eq_eqToHom F hK _

end Identity

section Composite

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space Z]

/-- The coefficient square of a composite: the datum of `g ∘ f` is the composite of the datum of
`f` over `g⁻¹ V` and the datum of `g` for `f_* F`, up to the transport along
`Finset.image_image` (`PullDatum.IsComposite`). -/
theorem kPull_composite (f : C(X,Y)) (g : C(Y,Z)) (F : HA.KComplex R X) (V : RigidCover Z) :
    PullDatum.IsComposite (kPullDatum f F (rigidPull g V))
      (kPullDatum g (kPush f F) V) (kPullDatum (g.comp f) F V) := by
  intro S
  have himg : imageLabels g (imageLabels f S) = imageLabels (g.comp f) S :=
    Finset.image_image
  have hK : inverseCompact f (inverseCompact g
        (rigidFace V (imageLabels g (imageLabels f S)))) =
      inverseCompact (g.comp f) (rigidFace V (imageLabels (g.comp f) S)) := by
    rw [himg]
    rfl
  refine Eq.trans (F.res_comp _ _ _ _ _) ?_
  exact kRes_cast F _ hK _ _

end Composite


variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
section Compact
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z]

theorem kCechPull_id [T2Space X] (F : HA.KComplex R X) :
    kCechPull (ContinuousMap.id X) F = 𝟙 (kCech F) := by
  refine colimit.hom_ext fun V => ?_
  refine (kCechPull_ι (ContinuousMap.id X) F V).trans ?_
  have h := PullDatum.pullback_identity _ (kPull_identity F V)
  rw [h]
  exact (Category.id_comp (kCechIn F V)).trans (Category.comp_id _).symm

/-- For compact faces only inclusion into the inverse image is used. -/
theorem kCechPull_comp [T2Space Y] [T2Space Z] (f : C(X,Y)) (g : C(Y,Z)) (F : HA.KComplex R X) :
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

/-! The finite-cover side of (A.4.1) and (A.4.6), using A.4.4 for compact X.
A cocone is specified on cohomology, with a relation for EVERY label refinement.
In contrast, the point-labelled complexes above are colimits before cohomology. -/
section Finite
variable {A B : Type} [Preorder A] [Preorder B] {I J : Type}

/-- A contravariant complex on the domain of the coefficients. -/
structure Sections (R A : Type) [CommRing R] [Preorder A] where
  obj : A → HA.ComplexOf R
  res : ∀ U V, V ≤ U → (obj U ⟶ obj V)
  unit : ∀ U, res U U le_rfl = 𝟙 _
  trans : ∀ U V W (h : V ≤ U) (k : W ≤ V), res U V h ≫ res V W k = res U W (k.trans h)

def Sections.pre (G : Sections R A) (f : B →o A) : Sections R B where
  obj a := G.obj (f a)
  res a b h := G.res (f a) (f b) (f.monotone h)
  unit _ := G.unit _
  trans _ _ _ _ _ := G.trans _ _ _ _ _

/-- Intersections, with the empty intersection included. -/
structure Faces (A I : Type) [Preorder A] where
  atSet : Finset I → A
  anti : Antitone atSet

def system (G : Sections R A) (U : Faces A I) : FaceSystem R I where
  obj S := G.obj (U.atSet S)
  map _ _ h := G.res _ _ (U.anti h)
  map_id _ := G.unit _
  map_comp _ _ _ _ _ := G.trans _ _ _ _ _

variable [LinearOrder I] [LinearOrder J]

def orientImage (g : J → I) (S : Finset J) := S.image g

def along (G : Sections R A) (f : B →o A) (U : Faces B I) (V : Faces A J)
    (g : J → I) (h : ∀ S : Finset J, V.atSet S ≤ f (U.atSet (orientImage g S))) :
    PullDatum g (system G V) (system (G.pre f) U) where
  app S := G.res _ _ (h S)
  naturality S T i := by
    dsimp only [system, Sections.pre]
    rw [G.trans, G.trans]

/-- For all label refinements, with the orientation sign and collapse-to-zero convention. -/
def restrict (G : Sections R A) (U : Faces A I) (V : Faces A J)
    (g : J → I) (h : ∀ S : Finset J, V.atSet S ≤ U.atSet (orientImage g S)) :
    (system G U).total ⟶ (system G V).total :=
  (along G (OrderHom.id) U V g h).pullback

/-- A finite indexed cover is retained with its actual intersections.
The displayed equations force the intersections, even for a repeated member. -/
structure FinCover (s : A → Set X) where
  size : ℕ
  member : Fin size → A
  covers : ∀ x : X, ∃ i, x ∈ s (member i)
  faces : Faces A (Fin size)
  exactFace : ∀ (S : Finset (Fin size)) (x : X),
    x ∈ s (faces.atSet S) ↔ ∀ i ∈ S, x ∈ s (member i)

variable {s : A → Set X}
abbrev Leg (G : Sections R A) (s : A → Set X) (q : ℤ) (M : ModuleCat.{0} R) :=
  ∀ U : FinCover s, (system G U.faces).total.homology q ⟶ M

def Compatible (G : Sections R A) (P : FinCover s → Prop) (q : ℤ)
    {M : ModuleCat.{0} R} (a : Leg G s q M) : Prop :=
  ∀ (U V : FinCover s), P U → P V → ∀ (g : Fin V.size → Fin U.size)
    (h : ∀ S, V.faces.atSet S ≤ U.faces.atSet (orientImage g S)),
    HomologicalComplex.homologyMap (restrict G U.faces V.faces g h) q ≫ a V = a U

/-- Universal property of the direct sum of the finite-cover cohomologies
modulo all refinement relations. Inadmissible covers carry the zero leg. -/
def IsDirectLimit (G : Sections R A) (P : FinCover s → Prop) (q : ℤ)
    {M : ModuleCat.{0} R} (a : Leg G s q M) : Prop :=
  (∀ U, ¬P U → a U = 0) ∧ Compatible G P q a ∧
  ∀ (N : ModuleCat.{0} R) (b : Leg G s q N), Compatible G P q b →
    ∃! u : M ⟶ N, ∀ U, P U → a U ≫ u = b U

/-- Specify the comparison on every finite refinement of a point-labelled cover.
There is no choice of a bare isomorphism. -/
def Matches (G : Sections R A) (P : FinCover s → Prop) (q : ℤ)
    (C : HA.ComplexOf R) (U : RigidCover X → Faces A (RigidIndex X))
    (ι : ∀ V, (system G (U V)).total ⟶ C) (a : Leg G s q (C.homology q)) : Prop :=
  IsDirectLimit G P q a ∧
  ∀ (V : RigidCover X) (W : FinCover s), P W →
    ∀ (g : Fin W.size → RigidIndex X)
      (h : ∀ S, W.faces.atSet S ≤ (U V).atSet (orientImage g S)),
    HomologicalComplex.homologyMap (ι V) q =
      HomologicalComplex.homologyMap (restrict G (U V) W.faces g h) q ≫ a W

/-- Descent test for A.4.6 and A.4.21. This includes the inverse image
cover with unchanged index set, and allows a further refinement. -/
def RealizesPull {t : B → Set Y} (G : Sections R A) (f : B →o A)
    (P : FinCover s → Prop) (Q : FinCover t → Prop) (q : ℤ)
    {C D : HA.ComplexOf R} (a : Leg G s q (C.homology q))
    (b : Leg (G.pre f) t q (D.homology q)) (u : D ⟶ C) : Prop :=
  ∀ (U : FinCover t) (V : FinCover s), Q U → P V →
    ∀ (g : Fin V.size → Fin U.size)
      (h : ∀ S, V.faces.atSet S ≤ f (U.faces.atSet (orientImage g S))),
    b U ≫ HomologicalComplex.homologyMap u q =
      HomologicalComplex.homologyMap (along G f U.faces V.faces g h).pullback q ≫ a V

end Finite

def openValue (F : OpenPresheaf R X) : Sections R (Opens X) where
  obj U := (openSectionsZero F).obj (op U)
  res _ _ h := openRestrictZero F h
  unit _ := openRestrictZero_id F _
  trans _ _ _ _ _ := openRestrictZero_comp F _ _

def compactValue (F : HA.KComplex R X) : Sections R (KSet X) where
  obj := F.obj
  res K L h := F.res K L h
  unit _ := F.res_id _
  trans _ _ _ _ _ := F.res_comp _ _ _ _ _

def opened (V : RigidCover X) : Faces (Opens X) (RigidIndex X) where
  atSet S := rigidOpenFace V S
  anti _ _ h := rigidOpenFace_antitone V h

def closed [CompactSpace X] (V : RigidCover X) : Faces (KSet X) (RigidIndex X) where
  atSet S := rigidFace V S
  anti _ _ h := rigidCompactFace_antitone V h

abbrev OpenFamily (X : Type) [TopologicalSpace X] :=
  FinCover (fun U : Opens X => (U : Set X))
abbrev CompactFamily (X : Type) [TopologicalSpace X] :=
  FinCover (fun K : KSet X => K.1)

/-- This predicate is automatic for open covers. It matters for compact ones. -/
def InteriorCover (U : CompactFamily X) : Prop :=
  ∀ x : X, ∃ i, x ∈ interior (U.member i).1

def openLeg (F : OpenPresheaf R X) (q : ℤ) :=
  Leg (openValue F) (fun U : Opens X => (U : Set X)) q ((sheafCech F).homology q)

def openComparison (F : OpenPresheaf R X) (q : ℤ) (a : openLeg F q) : Prop :=
  Matches (openValue F) (fun _ : OpenFamily X => True) q (sheafCech F)
    opened (sheafCechIn F) a

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

def compactLeg (F : HA.KComplex R X) (q : ℤ) :=
  Leg (compactValue F) (fun K : KSet X => K.1) q ((kCech F).homology q)

def compactComparison (F : HA.KComplex R X) (P : CompactFamily X → Prop)
    (q : ℤ) (a : compactLeg F q) : Prop :=
  Matches (compactValue F) P q (kCech F) closed (kCechIn F) a

/-- (A.9.1) with ordinary, fixed and compact supports versus A.4.3.
The second colimit is tested on all compatible families of module maps. -/
def OpenAgreement (F : HA.OpenModule R X) : Prop :=
  HA.OpenSheafCondition F → ∀ q : ℤ,
    (∃! a, openComparison F.diagram q a) ∧
    (∀ K, ∃! a, openComparison (Support.presheaf F.diagram K) q a) ∧
    (∀ (M : ModuleCat.{0} R) (b : ∀ K, (supportCech F.diagram K).homology q ⟶ M),
      (∀ K L (h : K ≤ L), HomologicalComplex.homologyMap (supportMono F.diagram h) q ≫ b L = b K) →
      ∃! u : (compactSupportCech F.diagram).homology q ⟶ M, ∀ K,
        HomologicalComplex.homologyMap (compactSupportCechIn F.diagram K) q ≫ u = b K)

/-- Literal finite-union reading of A.4.10 versus A.9.3. See the caveat
in the accompanying note. This is deliberately recorded only as a question. -/
def AllCompactComparisonQuestion (F : HA.KComplex R X) : Prop :=
  ∀ q, ∃! a, compactComparison F (fun _ => True) q a

/-- Separate reading using covers by compact neighbourhoods. -/
def InteriorComparisonQuestion (F : HA.KComplex R X) : Prop :=
  ∀ q, ∃! a, compactComparison F InteriorCover q a

def inverseOpens (f : C(X,Y)) : Opens Y →o Opens X :=
  ⟨inverseOpen f, fun _ _ h _ hx => h hx⟩

def inverseKSets (f : C(X,Y)) : KSet Y →o KSet X :=
  ⟨inverseCompact f, fun _ _ h => Set.preimage_mono h⟩

/-- A.9.4(i), testing the actual induced map on all finite representatives. -/
def OpenPullAgreement (f : C(X,Y)) (F : HA.OpenModule R X) : Prop :=
  ∀ (q : ℤ) (a : openLeg F.diagram q) (b : openLeg (HA.directOpen f F).diagram q),
    openComparison F.diagram q a → openComparison (HA.directOpen f F).diagram q b →
    RealizesPull (openValue F.diagram) (inverseOpens f)
      (fun _ : OpenFamily X => True) (fun _ : OpenFamily Y => True) q
      (C := sheafCech F.diagram) (D := sheafCech (pushforward f F.diagram))
      a b (sheafCechPull f F.diagram)

/-- A.9.4(ii) on each support. The map on the outer limit is already
determined by compactSupportPull_ι and the universal property in OpenAgreement. -/
def SupportPullAgreement (f : C(X,Y)) (hf : IsProperMap f) (F : HA.OpenModule R X) : Prop :=
  HA.OpenSheafCondition F → ∀ (K : KSet Y) (q : ℤ),
    let G := Support.presheaf F.diagram (supportInverse f hf K)
    let H := Support.presheaf (HA.directOpen f F).diagram K
    ∀ (a : openLeg G q) (b : openLeg H q),
      openComparison G q a → openComparison H q b →
      RealizesPull (openValue G) (inverseOpens f)
        (fun _ : OpenFamily X => True) (fun _ : OpenFamily Y => True) q
        (C := sheafCech G) (D := sheafCech H) a b (supportPull f hf F.diagram K)

/-- A.9.4(iii) versus A.4.21, with the same two cover conventions
available at the source and target. -/
def CompactPullAgreement (f : C(X,Y)) (F : HA.KComplex R X)
    (P : CompactFamily X → Prop) (Q : CompactFamily Y → Prop) : Prop :=
  ∀ (q : ℤ) (a : compactLeg F q) (b : compactLeg (kPush f F) q),
    compactComparison F P q a → compactComparison (kPush f F) Q q b →
    RealizesPull (compactValue F) (inverseKSets f) P Q q
      (C := kCech F) (D := kCech (kPush f F)) a b (kCechPull f F)

section Germs
variable (F : HA.OpenModule R X)

/-- The map from a single open neighbourhood to the colimit in (A.1.2). -/
def germ (K : KSet X) (U : Opens X) (h : K.1 ⊆ U.1) :
    F.obj U ⟶ HA.aroundSections F K.1 :=
  colimit.ι (HA.openAroundDiagram F K.1) (op ⟨U,h⟩)

omit [CompactSpace X] [T2Space X] in
theorem germ_naturality (K : KSet X) (U V : Opens X)
    (h : V ≤ U) (k : K.1 ⊆ V.1) :
    F.res U V h ≫ germ F K V k = germ F K U (k.trans h) :=
  colimit.w (HA.openAroundDiagram F K.1)
    (homOfLE (show (⟨V,k⟩ : HA.OpenAround K.1) ≤ ⟨U,k.trans h⟩ from h)).op

def germRestrict (K L : KSet X) (h : L ≤ K) :
    HA.aroundSections F K.1 ⟶ HA.aroundSections F L.1 :=
  colimit.desc (HA.openAroundDiagram F K.1)
    { pt := HA.aroundSections F L.1
      ι := { app := fun U => germ F L U.unop.val (Set.Subset.trans h U.unop.property)
             naturality := by
               intro U V i
               exact (germ_naturality F L U.unop.val V.unop.val (leOfHom i.unop)
                 (Set.Subset.trans h V.unop.property)).trans (Category.comp_id _).symm } }

omit [CompactSpace X] [T2Space X] in
theorem germ_restrict (K L : KSet X) (U : Opens X) (h : L ≤ K) (k : K.1 ⊆ U.1) :
    germ F K U k ≫ germRestrict F K L h = germ F L U (Set.Subset.trans h k) :=
  colimit.ι_desc _ _

/-- (A.1.2) as a compact module presheaf. -/
def onCompact : HA.CompactModule R X where
  obj K := HA.aroundSections F K.1
  res := germRestrict F
  res_id K := by
    refine colimit.hom_ext fun U => ?_
    exact (germ_restrict F K K U.unop.val le_rfl U.unop.property).trans (Category.comp_id _).symm
  res_comp K L M h k := by
    refine colimit.hom_ext fun U => ?_
    change germ F K U.unop.val U.unop.property ≫
      (germRestrict F K L h ≫ germRestrict F L M k) =
      germ F K U.unop.val U.unop.property ≫ germRestrict F K M (k.trans h)
    rw [← Category.assoc, germ_restrict, germ_restrict, germ_restrict]

/-- A shrinkage used to go from (A.9.1) to (A.9.2). -/
def Shrinks (V W : RigidCover X) : Prop :=
  ∀ x, closure (W.U x) ⊆ V.U x

omit [T2Space X] in
theorem shrinks_face {V W : RigidCover X} (h : Shrinks V W) (S : Finset (RigidIndex X)) :
    (rigidFace W S).1 ⊆ (rigidOpenFace V S).1 :=
  fun x hx => (mem_rigidOpenFace V S x).mpr (fun i hi => h i (hx i hi))

/-- The actual chain map at each shrinkage is induced by taking germs. -/
def germMap {V W : RigidCover X} (h : Shrinks V W) :
    FaceSystem.Hom (sheafSystem F.diagram V) (kSystem (singleK (onCompact F)) W) where
  app S := (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
    (germ F (rigidFace W S) (rigidOpenFace V S) (shrinks_face h S))
  naturality S T k := by
    let D := HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0
    change D.map (F.res (rigidOpenFace V S) (rigidOpenFace V T) (rigidOpenFace_antitone V k)) ≫
      D.map (germ F (rigidFace W T) (rigidOpenFace V T) (shrinks_face h T)) =
      D.map (germ F (rigidFace W S) (rigidOpenFace V S) (shrinks_face h S)) ≫
        D.map (germRestrict F (rigidFace W S) (rigidFace W T) (rigidCompactFace_antitone W k))
    rw [← D.map_comp, ← D.map_comp, germ_naturality, germ_restrict]

/-- A.9.3, final sentence: the comparison is specified on all shrunk covers. -/
def SheafChainAgreement : Prop :=
  HA.OpenSheafCondition F →
    ∃! c : sheafCech F.diagram ⟶ kCech (singleK (onCompact F)),
      IsIso c ∧ ∀ (V W : RigidCover X) (h : Shrinks V W),
        sheafCechIn F.diagram V ≫ c = (germMap F h).total ≫ kCechIn _ W

end Germs

/-- Enlargement on each finite cover uses exactly the same inclusion of
restriction kernels as the rigid complex. -/
def finiteEnlarge (F : OpenPresheaf R X) {K L : KSet X} (h : K ≤ L)
    (U : OpenFamily X) :
    FaceSystem.Hom (system (openValue (Support.presheaf F K)) U.faces)
      (system (openValue (Support.presheaf F L)) U.faces) where
  app S := (openZeroMap (Support.enlarge F h)).app (op (U.faces.atSet S))
  naturality _ _ i := (openZeroMap (Support.enlarge F h)).naturality
    (homOfLE (U.faces.anti i)).op

def EnlargeAgreement (F : HA.OpenModule R X) : Prop :=
  HA.OpenSheafCondition F → ∀ (K L : KSet X) (h : K ≤ L) (q : ℤ)
    (a : openLeg (Support.presheaf F.diagram K) q)
    (b : openLeg (Support.presheaf F.diagram L) q),
    openComparison (Support.presheaf F.diagram K) q a →
    openComparison (Support.presheaf F.diagram L) q b →
    ∀ U : OpenFamily X,
      a U ≫ HomologicalComplex.homologyMap (supportMono F.diagram h) q =
      HomologicalComplex.homologyMap (finiteEnlarge F.diagram h U).total q ≫ b U

/-- Scope of A.9.2–4, including compact supports. Nothing in this file
depends on this assertion. -/
def SheafQuestions (R : Type) [CommRing R] : Prop :=
  (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.OpenModule R X), OpenAgreement F ∧ EnlargeAgreement F ∧ SheafChainAgreement F) ∧
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(X,Y)) (F : HA.OpenModule R X),
    OpenPullAgreement f F ∧ ∀ hf : IsProperMap f, SupportPullAgreement f hf F)

/-- A.9.3–4 under either reading of finite compact cover. False means
all finite families with union X, true means their interiors cover as well.
The two readings must not be interchanged for an arbitrary presheaf. -/
def CompactQuestions (R : Type) [CommRing R] (requireInteriors : Bool) : Prop :=
  let P : ∀ {T : Type} [TopologicalSpace T], CompactFamily T → Prop :=
    fun {_} [_] U => if requireInteriors then InteriorCover U else True
  (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.KComplex R X) (q : ℤ), ∃! a, compactComparison F P q a) ∧
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(X,Y)) (F : HA.KComplex R X), CompactPullAgreement f F P P)

end ImplicitAtlas.Full.SA.RigidCech
end
