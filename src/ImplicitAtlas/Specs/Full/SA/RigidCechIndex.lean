import ImplicitAtlas.Specs.Full.SA.RigidCover

/-! Pardon A.9.1–3. The point labels are kept distinct even when opens agree.
The fixed order is used only to orient simplices. -/
open CategoryTheory TopologicalSpace
namespace ImplicitAtlas.Full.SA

/-- Point labels for the alternating face differential. -/
def RigidIndex (X : Type) := X

noncomputable instance (X : Type) : LinearOrder (RigidIndex X) :=
  by classical exact linearOrderOfSTO WellOrderingRel

/-- The coefficients used in (A.9.1), before imposing the sheaf condition. -/
abbrev OpenPresheaf (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :=
  (Opens X)ᵒᵖ ⥤ ModuleCat.{0} R

end ImplicitAtlas.Full.SA
