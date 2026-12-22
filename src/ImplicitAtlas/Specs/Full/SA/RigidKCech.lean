import ImplicitAtlas.Specs.Full.SA.RigidCechIndex
import ImplicitAtlas.Specs.Full.SA.FaceCech

/-!
# Rigid Čech cochains of a complex of K-presheaves

Pardon, Definition A.9.3, (A.9.2). Faces are intersections of closures.
A refinement keeps all the point labels and shrinks every such intersection.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (F : KPresheaf X)

/-- Restrict the complex to the compact faces of a rigid cover. -/
def kSystem (V : RigidCover X) : FaceSystem ℚ (RigidIndex X) where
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
private theorem hom_ext {A B : FaceSystem ℚ (RigidIndex X)} (u v : FaceSystem.Hom A B)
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
def kCechFunctor : RigidCover X ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ where
  obj V := (kSystem F V).total
  map f := (kRefine F (leOfHom f)).total
  map_id V := by
    change (kRefine F (le_refl V)).total = _
    rw [kRefine_id, FaceSystem.Hom.total_id]
  map_comp f g := by
    change (kRefine F ((leOfHom f).trans (leOfHom g))).total = _
    rw [kRefine_comp, FaceSystem.Hom.total_comp]

/-- Direct limit over covers, taken in cochain complexes. -/
def kCech : CochainComplex (ModuleCat.{0} ℚ) ℤ := colimit (kCechFunctor F)

/-- The structure cochain map from the total complex of one cover. -/
def kCechIn (V : RigidCover X) : (kSystem F V).total ⟶ kCech F :=
  colimit.ι (kCechFunctor F) V

theorem kCechIn_refine {V W : RigidCover X} (h : V ≤ W) :
    (kRefine F h).total ≫ kCechIn F W = kCechIn F V :=
  colimit.w (kCechFunctor F) (homOfLE h)

end ImplicitAtlas.Full.SA
end
