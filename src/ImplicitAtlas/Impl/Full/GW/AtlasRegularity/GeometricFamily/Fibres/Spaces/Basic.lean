import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresSpaces
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic

noncomputable section

open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
open Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyFibres.SpacesExist := by
  intro I g hg
  obtain ⟨SX, hSX⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Basic.proved I g hg
  obtain ⟨SH, hSH⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Basic.proved I g hg
  obtain ⟨C, hC, hU⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic.proved I g hg
  let S : FiberSpaces g :=
    { X := SX.X
      H := SH.H
      normX := SX.normX
      spaceX := SX.spaceX
      completeX := SX.completeX
      normH := SH.normH
      spaceH := SH.spaceH
      completeH := SH.completeH
      fld := SX.fld
      coeff := SX.coeff
      form := SH.form }
  refine ⟨S, ?_, ?_⟩
  · refine ⟨C, hC, ?_⟩
    filter_upwards [hU, hSX] with p hpU hpX ξ
    have hsq := hpX.2.1 ξ
    have hbound := hpU (S.fld p ξ) (S.coeff p ξ) (‖ξ‖ ^ 2) hsq
    simpa only [Real.sqrt_sq (norm_nonneg ξ)] using hbound
  · filter_upwards [hSX, hSH] with p hpX hpH
    exact ⟨hpX.1, hpH.1, hpX.2.1, hpH.2.1, hpX.2.2, hpH.2.2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Basic
