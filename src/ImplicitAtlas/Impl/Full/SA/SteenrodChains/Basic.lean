import ImplicitAtlas.Specs.Full.SA.SteenrodChains

/-!
# Unfolding lemmas for the Steenrod chain models (SA04)

rfl-level descriptions of the definitions of `Specs/Full/SA/SteenrodChains.lean`, the proof of
the constant-coefficient and relative part of `SteenrodChainsStatement`, and its reduction to
the open local-coefficient and finite CW statements.
-/

open CategoryTheory CochainComplex HomologicalComplex

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R]

theorem steenrodPushH_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) (d : ℤ) :
    steenrodPushH R f d = HomologicalComplex.homologyMap (steenrodPush R f) (-d) := rfl

theorem steenrodSubspaceInclusion_apply {X : Type} [TopologicalSpace X] (Z : Set X) (z : ↥Z) :
    steenrodSubspaceInclusion Z z = (z : X) := rfl

theorem relativeSteenrodChainsH_eq {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    relativeSteenrodChainsH R Z d =
      (mappingCone (steenrodPush R (steenrodSubspaceInclusion Z))).homology (-d) := rfl

theorem steenrodChainsToRelative_eq {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    steenrodChainsToRelative R Z d =
      HomologicalComplex.homologyMap (mappingCone.inr (steenrodPush R (steenrodSubspaceInclusion Z)))
        (-d) := rfl

theorem steenrodChainsConnecting_eq {X : Type} [TopologicalSpace X] (Z : Set X) (d : ℤ) :
    steenrodChainsConnecting R Z d =
      steenrodConnecting R (steenrodPush R (steenrodSubspaceInclusion Z)) d := rfl

theorem relativeLocalSteenrodH_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : AdaptedPartition R X} {B : AdaptedPartition R Y} {f : ContinuousMap X Y}
    {src : B.Refines →o A.Refines} (L : LocalLift R A B f src) (d : ℤ) :
    relativeLocalSteenrodH R L d = (mappingCone (L.pushforward R)).homology (-d) := rfl

/-- The constant-coefficient and relative parts of `SteenrodChainsStatement` hold. -/
theorem steenrodChainsConstantStatement (R : Type) [CommRing R] :
    SteenrodChainsConstantStatement R := by
  refine ⟨@fun X _ P p => ⟨nerveBasis R X P p⟩, @fun X _ d => steenrodPushH_id R X d,
    @fun X _ Y _ Z _ f g d => steenrodPushH_comp R f g d, @fun X _ Z d => ?_⟩
  obtain ⟨z₁, h₁⟩ := steenrodChains_exact_absolute R Z d
  obtain ⟨z₂, h₂⟩ := steenrodChains_exact_relative R Z d
  obtain ⟨z₃, h₃⟩ := steenrodChains_exact_subspace R Z d
  exact ⟨z₁, z₂, z₃, h₁, h₂, h₃⟩

theorem SteenrodChainsStatement.constant (R : Type) [CommRing R] :
    SteenrodChainsConstantStatement R := steenrodChainsConstantStatement R

theorem SteenrodChainsStatement.local {R : Type} [CommRing R] (h : SteenrodChainsStatement R) :
    SteenrodLocalStatement R := h.2.1

theorem SteenrodChainsStatement.finiteCW {R : Type} [CommRing R] (h : SteenrodChainsStatement R) :
    SteenrodFiniteCWStatement R := h.2.2

/-- The summary statement reduces to its open parts. -/
theorem steenrodChainsStatement_iff (R : Type) [CommRing R] :
    SteenrodChainsStatement R ↔ SteenrodLocalStatement R ∧ SteenrodFiniteCWStatement R :=
  ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨steenrodChainsConstantStatement R, h.1, h.2⟩⟩

end ImplicitAtlas.Full.SA
end
