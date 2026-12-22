import ImplicitAtlas.Specs.Full.SA.RigidKCech

/-! Maps out of the direct limit in Pardon (A.9.2). -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (F : KPresheaf X)
    {C : CochainComplex (ModuleCat.{0} ℚ) ℤ}

/-- Cochain maps out of the limit can be tested cover by cover. -/
theorem kCech_hom_ext {f g : kCech F ⟶ C}
    (h : ∀ V : RigidCover X, kCechIn F V ≫ f = kCechIn F V ≫ g) : f = g :=
  colimit.hom_ext (F := kCechFunctor F) h

variable (u : ∀ V : RigidCover X, (kSystem F V).total ⟶ C)
    (hu : ∀ (V W : RigidCover X) (h : V ≤ W), (kRefine F h).total ≫ u W = u V)

/-- Compatible maps of total complexes form a cocone over the refinement diagram. -/
def kCechCocone : Cocone (kCechFunctor F) where
  pt := C
  ι :=
    { app := u
      naturality := by
        intro V W f
        change _ = u V ≫ 𝟙 C
        rw [Category.comp_id]
        exact hu V W (leOfHom f) }

/-- The induced cochain map on rigid Čech cochains. -/
def kCechDesc : kCech F ⟶ C :=
  colimit.desc (kCechFunctor F) (kCechCocone F u hu)

theorem kCechIn_desc (V : RigidCover X) :
    kCechIn F V ≫ kCechDesc F u hu = u V :=
  colimit.ι_desc (kCechCocone F u hu) V

end ImplicitAtlas.Full.SA
end
