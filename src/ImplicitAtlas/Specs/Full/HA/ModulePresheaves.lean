import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-! Pardon A.1.1–4 and A.3.1–6. Restriction maps use direct, unopposed
arguments to match KComplex. No separation or compactness of X is needed
for the reindexing formulas themselves. -/
open CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

/-- Diagram with contravariant restriction, including the empty set. -/
structure ModuleDiagram (R I : Type) [CommRing R] [Preorder I] where
  obj : I → ModuleCat.{0} R
  res : ∀ U V : I, V ≤ U → (obj U ⟶ obj V)
  res_id : ∀ U, res U U le_rfl = 𝟙 (obj U)
  res_comp : ∀ U V W (h : V ≤ U) (k : W ≤ V),
    res U V h ≫ res V W k = res U W (k.trans h)

abbrev OpenModule (R X : Type) [CommRing R] [TopologicalSpace X] :=
  ModuleDiagram R (Opens X)
abbrev CompactModule (R X : Type) [CommRing R] [TopologicalSpace X] :=
  ModuleDiagram R (KSet X)

variable {R X Y I J : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  [Preorder I] [Preorder J]

/-- Underlying presheaf, literally of the form used in the rigid Čech construction. -/
def ModuleDiagram.diagram (F : ModuleDiagram R I) : Iᵒᵖ ⥤ ModuleCat.{0} R where
  obj U := F.obj U.unop
  map {U V} i := F.res U.unop V.unop (leOfHom i.unop)
  map_id _ := F.res_id _
  map_comp _ _ := (F.res_comp _ _ _ _ _).symm

abbrev ModuleDiagram.Hom (F G : ModuleDiagram R I) := F.diagram ⟶ G.diagram

def ModuleDiagram.along (F : ModuleDiagram R I) (f : J →o I) : ModuleDiagram R J where
  obj U := F.obj (f U)
  res U V h := F.res (f U) (f V) (f.monotone h)
  res_id _ := F.res_id _
  res_comp _ _ _ _ _ := F.res_comp _ _ _ _ _

def ModuleDiagram.alongMap {F G : ModuleDiagram R I} (f : J →o I) (u : F.Hom G) :
    (F.along f).Hom (G.along f) where
  app U := u.app (op (f U.unop))
  naturality _ _ i := u.naturality (homOfLE (f.monotone (leOfHom i.unop))).op

/-- A.1.3, including the empty covering. -/
def OpenSheafCondition (F : OpenModule R X) : Prop :=
  ∀ (A : Type) (U : A → Opens X) (s : ∀ a, F.obj (U a)),
    (∀ a b, F.res (U a) (U a ⊓ U b) inf_le_left (s a) =
            F.res (U b) (U a ⊓ U b) inf_le_right (s b)) →
    ∃! t : F.obj (⨆ a, U a), ∀ a, F.res _ (U a) (le_iSup U a) t = s a

def shKOne (F : CompactModule R X) : Prop :=
  Subsingleton (F.obj ⟨∅, isCompact_empty⟩)

/-- A.1.4, pairwise gluing. Pass the intersection with a proof of compactness,
automatic for Hausdorff X, rather than requiring it for all spaces. -/
def shKTwo (F : CompactModule R X) : Prop :=
  ∀ (A B U D : KSet X) (_ : U.1 = A.1 ∪ B.1) (_ : D.1 = A.1 ∩ B.1)
    (ha : A ≤ U) (hb : B ≤ U) (da : D ≤ A) (db : D ≤ B)
    (a : F.obj A) (b : F.obj B), F.res A D da a = F.res B D db b →
    ∃! z : F.obj U, F.res U A ha z = a ∧ F.res U B hb z = b

def directOpen (f : C(X,Y)) (F : OpenModule R X) : OpenModule R Y :=
  F.along ⟨fun U => ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩,
    fun U V h => show (f ⁻¹' U.1) ⊆ (f ⁻¹' V.1) from Set.preimage_mono (show U.1 ⊆ V.1 from h)⟩

def directCompact (f : C(X,Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : CompactModule R X) : CompactModule R Y :=
  F.along ⟨fun L => ⟨f ⁻¹' L.1, hf L⟩, fun U V h => show (f ⁻¹' U.1) ⊆ (f ⁻¹' V.1) from Set.preimage_mono (show U.1 ⊆ V.1 from h)⟩

/-- A.3.1(ii), degreewise proper pushforward. -/
def directK (f : C(X,Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : KComplex R X) : KComplex R Y where
  obj L := F.obj ⟨f ⁻¹' L.1, hf L⟩
  res K L h := F.res ⟨_, hf K⟩ ⟨_, hf L⟩ (Set.preimage_mono h)
  res_id _ := F.res_id _
  res_comp _ _ _ _ _ := F.res_comp _ _ _ _ _

/-- A.3.6. Injectivity is needed for the intersection condition, not for functoriality. -/
def inverseK (f : C(X,Y)) (_hf : Function.Injective f) (F : KComplex R Y) :
    KComplex R X where
  obj K := F.obj ⟨f '' K.1, K.2.image f.continuous⟩
  res K L h := F.res ⟨_, K.2.image f.continuous⟩ ⟨_, L.2.image f.continuous⟩
    (Set.image_mono h)
  res_id _ := F.res_id _
  res_comp _ _ _ _ _ := F.res_comp _ _ _ _ _

def directKFunctor (R : Type) [CommRing R] (f : C(X,Y))
    (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) : KComplex R X ⥤ KComplex R Y where
  obj := directK f hf
  map u := { app := fun K => u.app ⟨_, hf K⟩
             naturality := fun K L h => u.naturality ⟨_, hf K⟩ ⟨_, hf L⟩ (Set.preimage_mono h) }
  map_id _ := rfl
  map_comp _ _ := rfl

def inverseKFunctor (R : Type) [CommRing R] (f : C(X,Y))
    (hf : Function.Injective f) : KComplex R Y ⥤ KComplex R X where
  obj := inverseK f hf
  map u := { app := fun K => u.app ⟨_, K.2.image f.continuous⟩
             naturality := fun K L h => u.naturality ⟨_, K.2.image f.continuous⟩
               ⟨_, L.2.image f.continuous⟩ (Set.image_mono h) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A.1.2, stalks on compact sets. -/
def compactStalk (G : CompactModule R X) (x : X) : ModuleCat.{0} R :=
  G.obj ⟨{x}, isCompact_singleton⟩

/-- Open neighborhoods ordered by inclusion, with opposite used for colimits. -/
abbrev OpenAround (S : Set X) := {U : Opens X // S ⊆ U.1}

/-- Compact subsets ordered by inclusion, with opposite used for limits. -/
abbrev CompactInside (U : Opens X) := {K : KSet X // K.1 ⊆ U.1}

def openAroundDiagram (F : OpenModule R X) (S : Set X) :
    (OpenAround S)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (F.along (⟨Subtype.val, fun _ _ h => h⟩ : OpenAround S →o Opens X)).diagram

def compactInsideDiagram (G : CompactModule R X) (U : Opens X) :
    (CompactInside U)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (G.along (⟨Subtype.val, fun _ _ h => h⟩ : CompactInside U →o KSet X)).diagram

open CategoryTheory.Limits

def aroundSections (F : OpenModule R X) (S : Set X) : ModuleCat.{0} R :=
  colimit (openAroundDiagram F S)

def openStalk (F : OpenModule R X) (x : X) : ModuleCat.{0} R :=
  aroundSections F {x}

def insideSections (G : CompactModule R X) (U : Opens X) : ModuleCat.{0} R :=
  limit (compactInsideDiagram G U)

end ImplicitAtlas.Full.HA
end
