import ImplicitAtlas.Specs.Full.GA.VirtualOrientation

/-!
# Projections of the summary statement `AtlasGeometry` (card GA07)

`AtlasGeometry` is a transparent conjunction of five parameter-free statements, so each block
is recovered by an anonymous projection, and the locked equivalences of `Targets/GA07.lean`
hold by `Iff.rfl` for the GA definitions themselves.
-/

namespace ImplicitAtlas.Full.GA

theorem AtlasGeometry.labels (h : AtlasGeometry) : LabelsGeometry := h.1

theorem AtlasGeometry.footprints (h : AtlasGeometry) : FootprintGeometry := h.2.1

theorem AtlasGeometry.restriction (h : AtlasGeometry) : RestrictionGeometry := h.2.2.1

theorem AtlasGeometry.orientation (h : AtlasGeometry) : OrientationGeometry := h.2.2.2.1

theorem AtlasGeometry.relative (h : AtlasGeometry) : RelativeOrientationGeometry := h.2.2.2.2

theorem atlasGeometry_iff :
    AtlasGeometry ↔ LabelsGeometry ∧ FootprintGeometry ∧ RestrictionGeometry ∧
      OrientationGeometry ∧ RelativeOrientationGeometry :=
  Iff.rfl

/-- Blocks of `LabelsGeometry` (Pardon 3.1.1 (i)–(ii), 4.0.1) for a fixed label system. -/
theorem LabelsGeometry.cardGamma {ι : Type} (L : Labels.{0,0} ι) [DecidableEq ι]
    (I J : Finset ι) (h : I ⊆ J) (R : Type) [CommRing R] [FiniteDimensional ℝ (E L I)]
    (H : LabelsGeometry) : cardGamma L I :=
  (H ι L I J h R).1

/-- Blocks of `RestrictionGeometry` (Pardon 3.2.3, 5.1.1) for a fixed atlas. -/
theorem RestrictionGeometry.boundary {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d) (H : RestrictionGeometry) :
    BoundaryRestrictionValid A :=
  (H ι X d A).1

theorem RestrictionGeometry.subatlas {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d) (H : RestrictionGeometry) :
    FiniteSubatlasExists A :=
  (H ι X d A).2.1

end ImplicitAtlas.Full.GA
