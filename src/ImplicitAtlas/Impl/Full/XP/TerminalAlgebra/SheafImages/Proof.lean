import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FilteredIntersection
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.DirectCompact
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.DirectOpen
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.CechPullback
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiber
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.InverseK

/-! Pardon, arXiv:1309.2370v6, Appendices A.1, A.3 and A.4: comparison of compact and open
sheaves, proper pushforward, inverse images and finite maps, assembled from the constituent
modules of this directory. -/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

/-- The collected statements of Pardon A.1 and A.3--A.4 on sheaves and their images. -/
theorem images_proved :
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
      (∀ (f : C(X, Y)) (F : OpenComplex R X), DirectHomOpenStatement f F)) := by
  intro R X Y _ _ _ _ _ _ _
  refine ⟨SheafImages.filtered_sections, SheafImages.sheaf_equivalence, presheafAdjunction R X,
    SheafImages.intersection_neighborhoods X, fun f hf => SheafImages.proper_neighborhoods f hf,
    fun f hf F => ⟨SheafImages.proper_sheaf_comparison f hf F, SheafImages.direct_open_sections f F,
      SheafImages.cech_pullback f F, SheafImages.cech_compact_pullback f hf F,
      SheafImages.cech_finite_fiber f hf F⟩,
    fun f hf G => SheafImages.direct_compact_sections f hf G,
    fun f hf G => SheafImages.direct_hom_compact f hf G,
    fun f hi G => ImplicitAtlas.Full.HA.inverse_hom_compact f hi G,
    fun f F => SheafImages.direct_hom_open f F⟩

end ImplicitAtlas.Full.XP
