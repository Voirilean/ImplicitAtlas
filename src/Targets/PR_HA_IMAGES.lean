import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_images :
  (∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
      FilteredIntersectionStatement R X ∧ SheafEquivalenceStatement R X ∧
      PresheafAdjunctionStatement R X ∧ IntersectionNeighborhoodStatement X ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)),
          ProperNeighborhoodStatement (f := f) (hf := hf)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X),
          ProperSheafComparisonStatement (f := f) (hf := hf) (F := F) ∧
          DirectOpenStatement (f := f) (F := F) ∧ PullbackStatement f F ∧
          CompactPullbackStatement (f := f) (hf := hf) (F := F) ∧
          FiniteFiberStatement (f := f) (hf := hf) (F := F)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : CompactModule R X),
          DirectCompactStatement (f := f) (hf := hf) (G := G)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : KComplex R X),
          DirectKStatement (f := f) (hf := hf) (G := G)) ∧
      (∀ (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y),
          InverseKStatement (f := f) (hi := hi) (G := G)) ∧
      (∀ (f : C(X, Y)) (F : OpenComplex R X), DirectHomOpenStatement f F)) :=
  images_proved

end ImplicitAtlas.Full.XP
