import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.Basic

/-!
# Reduction of `AtlasFamily.Fibres` to `Spaces`, `Residual`, `Insert`, and `Return`
-/

noncomputable section
open Filter Topology
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.Fibres := by
  intro I g hg
  obtain ⟨S, hS⟩ := Spaces.Basic.proved I g hg
  obtain ⟨F, pts, radius, hrad, hF0, ⟨r, hr, hball⟩, heq⟩ :=
    Residual.Basic.proved I g S hg hS
  obtain ⟨preRaw, forward, hpre0, hins⟩ :=
    Insert.Basic.proved I g S hg hS
  obtain ⟨back, hret⟩ :=
    Return.Basic.proved I g S hg hS
  let w : W g :=
    { f := fun p =>
        { X := S.X p
          H := S.H p
          F := F p }
      fld := S.fld
      coeff := S.coeff
      form := S.form
      pts := pts
      radius := radius
      pre := fun p κ => preRaw p κ.val
      back := back
      forward := forward }
  refine ⟨w, ?_, hF0, fun p => hpre0 p, hrad, ?_, ?_⟩
  · intro p
    exact S.completeX p
  · obtain ⟨C, hC, hsob⟩ := hS.1
    refine ⟨C, r, hC, hr, ?_⟩
    filter_upwards [hball, hsob] with p hbp hsp ξ
    exact ⟨hbp ξ, hsp ξ⟩
  · filter_upwards [hS.2, heq, hins, hret] with p hSp heqp hinsp hretp
    exact ⟨hSp, heqp, fun κ => hinsp.1 κ.val, hinsp.2, hretp⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Basic
