import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Bounds

/-!
# Pardon B.7.3–4 · Parallel Transport and Gluing Matrix Defect (`Commutator`)

Assembles `ImplicitAtlas.Full.GW.AtlasFamilyNeck.Commutator` from the pointwise commutator
identity (`Algebra.lean`) and the uniform smoothness and exponential-decay derivative bounds
(`Bounds.lean`).
-/

noncomputable section
open scoped Topology
open Filter
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Basic

theorem proved : Commutator := by
  intro I g w σ hg hw _hσ _htb R hR
  obtain ⟨C, hC_pos, hB⟩ := eventually_bounds hg hR.1
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hform_0_all := hR.2.self_of_nhds
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hΩ_nhds, hB, hw.2.2.2.2.2, hR.2] with p hp hBp hwp hform_p_all
  intro j ha
  refine ⟨M_mat g R p j, K_mat g p j, hBp j ha, ?_⟩
  intro ξ η heq y hy
  exact commutator_identity hg hp hwp.1 (hwp.2.2.2.1 ξ) (hwp.2.2.2.2 η) heq j ha
    (hR.1 j).1 (fun b z hz => hform_p_all (w.forward p ξ) j b z hz)
    (fun b z hz => hform_0_all ξ j b z hz) hy

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Basic
