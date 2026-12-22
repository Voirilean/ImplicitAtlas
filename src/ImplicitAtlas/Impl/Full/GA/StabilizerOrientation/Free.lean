import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

/-! # Free stabilizer action implies local orientability (card GA06)

If no non-trivial element of `Γ I` fixes a regular zero of the section `s_I`, then the only
stabilizer element is `g = 1`, which acts by the identity on both lines `o_E` and `o_reg`
(`obsLineAction_one`, `chartLineAction_one`), so the intertwining condition of
`LocallyOrientable` holds over every coefficient ring.  This is a genuine special case; it does
not use any sign computation. -/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- The stabilizers of regular zeros are trivial. -/
def FreeAtRegularZeros (A : Atlas X ι d) : Prop :=
  ∀ (I : Finset ι) (x : ↥(A.charts.reg I)), x.val ∈ extraZero A.charts ∅ I →
    ∀ g : Gamma A.lab I, A.charts.act I g x.val = x.val → g = 1

/-- A free action at regular zeros is locally orientable over every coefficient ring. -/
theorem locallyOrientableOver_of_free (A : Atlas X ι d) (R : Type) [CommRing R]
    (hfree : FreeAtRegularZeros A) : LocallyOrientableOver A R := by
  intro I x hx g h f
  obtain rfl := hfree I x hx g h
  rw [obsLineAction_one, chartLineAction_one A I x h, Category.id_comp, Category.comp_id]

/-- A free action at regular zeros is locally orientable over `ℤ`. -/
theorem locallyOrientable_of_free (A : Atlas X ι d) (hfree : FreeAtRegularZeros A) :
    LocallyOrientable A :=
  locallyOrientableOver_of_free A ℤ hfree

/-- If every `Γ I` is trivial, the atlas is locally orientable over every coefficient ring. -/
theorem locallyOrientableOver_of_subsingleton (A : Atlas X ι d) (R : Type) [CommRing R]
    (h : ∀ I : Finset ι, Subsingleton (Gamma A.lab I)) : LocallyOrientableOver A R :=
  locallyOrientableOver_of_free A R fun I _ _ g _ => (h I).elim g 1

end ImplicitAtlas.Full.GA
end
