import ImplicitAtlas.Impl.Full.GA.VirtualOrientation.FootprintCorrection

open ImplicitAtlas.Full.GA

theorem verify_footprint_spec_correction :
    (FootprintGeometry ↔
      ∀ (ι : Type) (L : Labels.{0,0} ι) [DecidableEq ι] (C : Charts.{0,0,0} L)
      (P : Footprints C) (I J : Finset ι) (h : I ⊆ J),
      Compatible P → GammaKernelEquiv L h ∧ FootprintQuotientHomeo P h) ∧
      (¬ FootprintCorrection.LegacyFootprintGeometry) ∧
      FootprintGeometry :=
  ⟨Iff.rfl, FootprintCorrection.not_legacy, FootprintCorrection.corrected⟩
