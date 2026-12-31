import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Forward
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Backward

/-! Real kernel comparison for the split operator on the normalization,
Pardon, Appendix B, (B.5.8) and the index calculation after (B.10.5). -/

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.NodalIndex

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Basic

theorem proved : ImplicitAtlas.Full.GW.NodalIndex.KernelComparison := by
  intro Γ A ι _ _ _ B hB n d τ hs k hk W Y _ _ _ _ _ _ RW RY D hsplit
  obtain ⟨C,hC,hD,hkill⟩ := hsplit
  let B₀ : CompactNormalizedBundle Γ.N A ι := { B with Γ := C, smoothΓ := hC }
  have hB₀ : HolomorphicCharts Γ B₀ := hB
  have hs₀ : SplitFrames Γ B₀ d τ := hs
  have hk₀ : Kills B₀ d τ := hkill
  exact ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.compare hB₀ hs₀ hk hD (forward hB₀ hs₀ hk₀) (backward hB₀ hs₀ hk₀)

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Basic
