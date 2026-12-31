import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Construct
import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Weighted
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof

/-! Pardon, Lemma B.5.2. Start with the given Fredholm row on the
normalization, then impose matching and incidence before stabilization. -/

noncomputable section
namespace ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm

theorem nodal_index_transfer : NodalIndexTransferStatement := by
  intro Surf A ι _ _ _ B k _ W Y _ _ _ _ _ _ RW D m₀ hD r n ℓ p q T hd l rgt t hl hr ht m L D₀
  obtain ⟨hclosed, hfin⟩ := nodalSubspaceClosedFiniteCodim p l rgt t T
  have hcod := exact_codimension B RW p q T l rgt t hd hl hr ht
  obtain ⟨h0, hi⟩ := Stability.restriction_stable W Y D L hclosed hfin hD.1
  have hi₀ : operatorIndex D₀ = m - 2 * (ℓ : ℤ) := by
    change operatorIndex (D.comp L.subtypeL) = m₀ - (n : ℤ) * r - 2 * (ℓ : ℤ)
    rw [hi, hD.2]
    change (Module.finrank ℝ (W ⧸ L) : ℤ) = (n : ℤ) * r + 2 * (ℓ : ℤ) at hcod
    rw [hcod]
    ring
  refine ⟨hclosed, hfin, hcod, h0, hi₀, ?_⟩
  intro E _ _ _ b K hK D₁ m₁
  haveI : CompleteSpace L := hclosed.completeSpace_coe
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hb, hib⟩ := Stability.extension_stable L Y E D₀ b h0
  obtain ⟨h1, hi1⟩ := Stability.compact_stable (D₀.coprod b) K hb hK
  have hi₁ : operatorIndex D₁ = m₁ :=
    hi1.trans (hib.trans (congrArg (fun z : ℤ => z + (Module.finrank ℝ E : ℤ)) hi₀))
  exact ⟨h1, hi₁, transfer_weighted D₁ h1 hi₁⟩

end ImplicitAtlas.Full.GW.NodalIndex
end
