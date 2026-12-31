import Mathlib
import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Proof
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitDbar
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PairingRange
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.AnnihilatorSurj

/-!
# Cokernel comparison for the split operator (Pardon B.5.2, Lemma B.5.2, (B.5.8))

Proves `ImplicitAtlas.Full.GW.NodalIndex.CokernelComparison` by combining:
1. Closed range and finite-dimensional cokernel of `D₀` from `CompactFredholm`.
2. The global real pairing `pairing : DualSpace d →ₗ[ℝ] (Y →L[ℝ] ℝ)` vanishing on `range D₀`
   (`pairing_range_eq_zero`), injective (`pairing_injective`), and surjective onto continuous
   annihilators of `range D₀` (`pairing_surjective_annihilator`).
3. The finite-dimensional duality reduction `DualAlg.cokernelEquivOfPairing`.
-/

noncomputable section

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Basic

set_option maxHeartbeats 600000 in
theorem proved : ImplicitAtlas.Full.GW.NodalIndex.CokernelComparison := by
  intro Γ A ι _ _ _ B hHol n d τ hSplit k hk W Y _ _ _ _ _ _ RW RY D₀ hOp
  obtain ⟨Conn, hConn, hD₀, hKillRaw⟩ := hOp
  let B₀ : CompactNormalizedBundle Γ.N A ι := { B with Γ := Conn, smoothΓ := hConn }
  have hHol₀ : HolomorphicCharts Γ B₀ := hHol
  have hSplit₀ : SplitFrames Γ B₀ d τ := hSplit
  have hk1 : 1 ≤ k := by
    have := hk
    unfold IsStandingOrder at this
    omega
  have hKill : ∀ (P : SplitPatch B₀ d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B₀.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0 :=
    fun P y hy v => SplitPatch.coordFrame_killed hHol₀ P hKillRaw hy v
  obtain ⟨C⟩ := nonempty_splitBallCover hHol₀ hSplit₀
  have hs := SemiFredholm.proved Γ.N A ι B₀ k hk W Y RW RY D₀ hD₀
  have hc := Cokernel.proved Γ.N A ι B₀ k hk W Y RW RY D₀ hD₀
  exact cokernelEquivOfPairing D₀ hs.1 hc (pairing hHol₀ C RY)
    (fun g w => pairing_vanishes_on_range hHol₀ hKill C RW RY hD₀ g w)
    (pairing_injective hHol₀ hSplit₀ C RY)
    (fun Λ hΛ => ⟨annihilatorDual hHol₀ hSplit₀ hKill hk1 RW RY D₀ hD₀ Λ hΛ,
      pairing_surjective_annihilator hHol₀ hSplit₀ hKill hk1 C RW RY D₀ hD₀ Λ hΛ⟩)

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Basic
end
