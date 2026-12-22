import ImplicitAtlas.Specs.Full.SA.RigidCechIndex
import ImplicitAtlas.Specs.Full.SA.FaceCech

/-!
# Čech cochains of open presheaves on rigid covers

Pardon, Definition A.9.2, (A.9.1). Each point is a separate vertex.
The construction only uses the restriction laws, so it works before imposing gluing.
-/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
variable (F : OpenPresheaf R X)

/-- Regard the coefficients as a presheaf of complexes concentrated in degree zero. -/
def openSectionsZero : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  F ⋙ HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0

/-- Restriction on sections in degree zero. -/
def openRestrictZero {U V : Opens X} (h : V ≤ U) :
    (openSectionsZero F).obj (op U) ⟶ (openSectionsZero F).obj (op V) :=
  (openSectionsZero F).map (homOfLE h).op

theorem openRestrictZero_id (U : Opens X) :
    openRestrictZero F (le_refl U) = 𝟙 ((openSectionsZero F).obj (op U)) := by
  unfold openRestrictZero
  rw [Subsingleton.elim (homOfLE (le_refl U)).op (𝟙 (op U))]
  exact (openSectionsZero F).map_id _

theorem openRestrictZero_comp {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) :
    openRestrictZero F h ≫ openRestrictZero F k = openRestrictZero F (k.trans h) := by
  unfold openRestrictZero
  rw [← Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The face with labels S carries the sections on the intersection of its opens. -/
def sheafSystem (V : RigidCover X) : FaceSystem R (RigidIndex X) where
  obj S := (openSectionsZero F).obj (op (rigidOpenFace V S))
  map S T h := openRestrictZero F (rigidOpenFace_antitone V (S := S) (T := T) h)
  map_id S := openRestrictZero_id F (rigidOpenFace V S)
  map_comp _ _ _ _ _ := openRestrictZero_comp F _ _

theorem sheafSystem_obj (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (sheafSystem F V).obj S =
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (F.obj (op (rigidOpenFace V S))) := rfl

variable {V W Z : RigidCover X}

/-- Refinement fixes all labels and restricts on each corresponding intersection. -/
def sheafRefine (h : V ≤ W) : FaceSystem.Hom (sheafSystem F V) (sheafSystem F W) where
  app S := openRestrictZero F (rigidOpenFace_refine h S)
  naturality S T i := by
    change openRestrictZero F (rigidOpenFace_antitone V (S := S) (T := T) i) ≫
      openRestrictZero F (rigidOpenFace_refine h T) =
      openRestrictZero F (rigidOpenFace_refine h S) ≫
      openRestrictZero F (rigidOpenFace_antitone W (S := S) (T := T) i)
    rw [openRestrictZero_comp, openRestrictZero_comp]

omit [TopologicalSpace X] in
private theorem faceHom_eq {A B : FaceSystem R (RigidIndex X)} {u v : FaceSystem.Hom A B}
    (h : ∀ S, u.app S = v.app S) : u = v := by
  cases u
  cases v
  congr
  exact funext h

theorem sheafRefine_id (V : RigidCover X) :
    sheafRefine F (le_refl V) = FaceSystem.Hom.id (sheafSystem F V) :=
  faceHom_eq fun S => openRestrictZero_id F (rigidOpenFace V S)

theorem sheafRefine_comp (h : V ≤ W) (k : W ≤ Z) :
    (sheafRefine F h).comp (sheafRefine F k) = sheafRefine F (h.trans k) :=
  faceHom_eq fun S =>
    openRestrictZero_comp F (rigidOpenFace_refine h S) (rigidOpenFace_refine k S)

/-- The directed diagram in (A.9.1), with total cochain maps for refinements. -/
def sheafCechFunctor : RigidCover X ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj V := (sheafSystem F V).total
  map f := (sheafRefine F (leOfHom f)).total
  map_id V := by
    change (sheafRefine F (le_refl V)).total = _
    rw [sheafRefine_id, FaceSystem.Hom.total_id]
  map_comp f g := by
    rw [← FaceSystem.Hom.total_comp, sheafRefine_comp]

/-- Čech cochains, formed as a colimit in cochain complexes. -/
def sheafCech : CochainComplex (ModuleCat.{0} R) ℤ := colimit (sheafCechFunctor F)

/-- Canonical map from the complex of a single rigid cover. -/
def sheafCechIn (V : RigidCover X) : (sheafSystem F V).total ⟶ sheafCech F :=
  colimit.ι (sheafCechFunctor F) V

theorem sheafCechIn_refine (h : V ≤ W) :
    (sheafRefine F h).total ≫ sheafCechIn F W = sheafCechIn F V :=
  colimit.w (sheafCechFunctor F) (homOfLE h)

end ImplicitAtlas.Full.SA
end
