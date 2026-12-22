import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.SheafComparison

/-! Pardon 4.1.3, A.1.2–8, A.3.5. A rank-one local system and its sections.
The fibre identifications below are only the *type* of candidate identifications.
No compatibility, existence, or local homology comparison is postulated. -/
noncomputable section
open CategoryTheory TopologicalSpace
namespace ImplicitAtlas.Full.GA

structure OrientationSystem (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] where
  openModule : HA.OpenModule R X
  sheaf : HA.OpenSheafCondition openModule
  rankOne : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U),
    Nonempty ((HA.restrictOpen openModule U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram)

variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : OrientationSystem X R)

def OrientationSystem.fiber (x : X) : ModuleCat.{0} R := HA.openStalk O.openModule x

def OrientationSystem.compact : HA.CompactModule R X := HA.alphaToCompact O.openModule

/-- The comparison to be proved on the spaces in A.1.8, with the actual unit
and counit on diagrams. No separation hypothesis is needed for the carrier. -/
def OrientationSystem.OpenCompactComparison [T2Space X] [LocallyCompactSpace X] : Prop :=
  HA.CompactSheafCondition O.compact ∧
  HA.OpenSheafCondition (HA.alphaToOpen O.compact) ∧
  IsIso (HA.alphaUnit O.openModule) ∧ IsIso (HA.alphaCounit O.compact)

/-- Local representation on an arbitrary subset, including non-open subsets. -/
def IsSection (K : Set X) (s : ∀ x : ↥K, O.fiber x.val) : Prop :=
  ∀ x : ↥K, ∃ (V : Opens X) (_ : x.val ∈ V) (a : O.openModule.obj V),
    ∀ (y : ↥K) (hy : y.val ∈ V), s y = HA.openGerm O.openModule V y.val hy a

/-- Relative sections of the restriction vanish along the specified subset. -/
def IsRelativeSection (B K : Set X) (s : ∀ x : ↥K, O.fiber x.val) : Prop :=
  IsSection O K s ∧ ∀ x : ↥K, x.val ∈ B → s x = 0

theorem isSection_open_iff (U : Opens X) (s : HA.GermFamily O.openModule U) :
    IsSection O U.1 s ↔ HA.LocallyRepresented O.openModule U s := Iff.rfl

/-- The associated sheaf on an open set is exactly our module of germ families. -/
def sectionToSheafification (U : Opens X) (s : HA.GermFamily O.openModule U)
    (hs : IsSection O U.1 s) : (HA.sheafifyOpen O.openModule).obj U :=
  ⟨s, hs⟩

theorem isSection_germFamilyMap (U : Opens X) (a : O.openModule.obj U) :
    IsSection O U.1 (HA.germFamilyMap O.openModule U a).val :=
  (HA.germFamilyMap O.openModule U a).property

theorem sectionToSheafification_germFamilyMap (U : Opens X) (a : O.openModule.obj U) :
    sectionToSheafification O U (HA.germFamilyMap O.openModule U a).val (isSection_germFamilyMap O U a) =
      (HA.germFamilyMap O.openModule U a : (HA.sheafifyOpen O.openModule).obj U) := rfl

variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- The type appearing in Definition 4.1.3, before imposing descent. -/
abbrev OrientationIdentification (A : Atlas X ι d) (R : Type) [CommRing R]
    (O : OrientationSystem X R) :=
  ∀ (I : Finset ι) (x : X) (y : A.Regular I),
    Foot A.transitions ∅ I y.val (A.base x) →
      (O.fiber x ≃ₗ[R] (ObsLine A.lab I R →ₗ[R] chartLine A I y R))

end ImplicitAtlas.Full.GA
end
