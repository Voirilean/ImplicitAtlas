import ImplicitAtlas.Specs.Full.SA.RigidOpenCech

/-! The universal mapping property of (A.9.1), stated in terms of refinements. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
variable (F : OpenPresheaf R X) {C : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Compare two maps on Čech cochains by testing all rigid covers. -/
theorem sheafCech_hom_ext {f g : sheafCech F ⟶ C}
    (h : ∀ V, sheafCechIn F V ≫ f = sheafCechIn F V ≫ g) : f = g :=
  colimit.hom_ext (F := sheafCechFunctor F) h

variable (a : ∀ V : RigidCover X, (sheafSystem F V).total ⟶ C)
  (ha : ∀ {V W : RigidCover X} (h : V ≤ W), (sheafRefine F h).total ≫ a W = a V)

/-- A compatible family of maps out of rigid covers descends to the cochain complex. -/
def sheafCechDesc : sheafCech F ⟶ C :=
  colimit.desc (sheafCechFunctor F) {
    pt := C
    ι := {
      app := a
      naturality := by
        intro V W f
        exact (ha (leOfHom f)).trans (Category.comp_id (a V)).symm } }

theorem sheafCechIn_desc (V : RigidCover X) :
    sheafCechIn F V ≫ sheafCechDesc F a ha = a V := by
  unfold sheafCechIn sheafCechDesc
  rw [colimit.ι_desc]

end ImplicitAtlas.Full.SA
end
