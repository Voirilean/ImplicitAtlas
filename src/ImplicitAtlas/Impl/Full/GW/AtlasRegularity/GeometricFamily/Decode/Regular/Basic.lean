import ImplicitAtlas.Specs.Full.GW.AtlasFamilyDecode
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.SmoothReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Node

/-!
# Regularity and Gromov–Witten equation for decoded zeros (`XT3_GW_REG_FAMILY_DECODE_REGULAR`)

Combines interior elliptic regularity on the smooth locus (`SmoothReg.contMDiffAt_top_of_regular`)
with puncture removal and `C^∞` bootstrap at node preimages (`Node.contMDiffAt_top_and_eq_of_node`)
to prove `ImplicitAtlas.Full.GW.AtlasFamilyDecode.Regular`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyDecode.Regular := by
  intro I g w hg hw
  letI := I.J.ac.manifold
  have hΩ_open : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΩ_zero : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, r, hC, hr, hemb⟩ := hw.2.2.2.2.1
  refine ⟨r, hr, ?_⟩
  filter_upwards [hΩ_open.mem_nhds hΩ_zero, hemb, hw.2.2.2.2.2] with p hp hemb_p hgood_p
  obtain ⟨hsp, heq, _⟩ := hgood_p
  intro ξ _hξ hdom hF
  have hres : w.ResidueAt p ξ ((w.f p).F ξ) := heq.1 ξ hdom
  obtain ⟨hx', _, hgw_reg⟩ := gwResidual_eq_zero_of_regular hres hF
  have hemb_node := (hemb_p ξ).2.2.2
  refine ⟨?_, ?_⟩
  · intro z
    by_cases hreg : ((g.D.norm p).ν z).val ∈ g.D.reg
    · exact contMDiffAt_top_of_regular hg hp hsp hdom hres hF z hreg
    · exact (contMDiffAt_top_and_eq_of_node hg hp hdom hsp hres hF hC hemb_node hx' hreg).1
  · intro hx z v
    by_cases hreg : ((g.D.norm p).ν z).val ∈ g.D.reg
    · exact hgw_reg z hreg v
    · exact (contMDiffAt_top_and_eq_of_node hg hp hdom hsp hres hF hC hemb_node hx hreg).2 v

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Basic
