import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.DirectCompact

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_proper_sheaf_comparison :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X), ProperSheafComparisonStatement (f := f) (hf := hf) (F := F) :=
  @proper_sheaf_comparison

theorem verify_direct_compact_sections :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : CompactModule R X), DirectCompactStatement (f := f) (hf := hf) (G := G) :=
  @direct_compact_sections

theorem verify_direct_hom_compact :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : KComplex R X), DirectKStatement (f := f) (hf := hf) (G := G) :=
  @direct_hom_compact

end ImplicitAtlas.Full.XP.SheafImages
