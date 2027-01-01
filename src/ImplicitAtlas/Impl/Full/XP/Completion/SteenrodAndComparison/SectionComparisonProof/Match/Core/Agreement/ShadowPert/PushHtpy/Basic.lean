import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.Extend
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Basic

/-!
# Homotopy invariance of the virtual fundamental class functional on nerves

Proves `SectionMatchNerveHomotopyStatement` (`XT3_SHADOW_PERT_HOMOTOPY_PUSH_NERVE_HTPY`): for a
section homotopy `H` with compact zero track contained in a compact set `L`, and a nerve `d`-cocycle
`c` of a partition `P` of `L`, the virtual fundamental class functionals `v₁, v₂` of the two ends
agree on the compact Čech classes representing `(pull c) · boundaryGen Dᵢ`.

The proof builds a single open neighbourhood `U ⊇ L` and a global Čech class `α` on `(U, ∅)` with
coefficients in `o_B ⊗ o_E^∨` extending `c` (`exists_nerve_extension`), obtains the comparison
homomorphisms `ψ₁, ψ₂` and open-compact comparisons `Φ₁, Φ₂` from `EulerData.Data.proved`, verifies
`IsRestriction` at both ends, and invokes `EulerData.Homotopy.proved`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

private theorem castCompactCechH_heq' {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    (x : HA.compactCechH (VA.orientationComplex O B₁) d₁) :
    HEq (castCompactCechH O hB hd x) x := by
  subst hB; subst hd; exact HEq.rfl

/-- Main theorem for `XT3_SHADOW_PERT_HOMOTOPY_PUSH_NERVE_HTPY`. -/
theorem proved : SectionMatchNerveHomotopyStatement := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor ι₁ ι₂ _ _ _ _ s₁ s₂ _ _ A₁ _ A₂ _ D₁ D₂
    d hdr hq H hH0 hH1 hK L hL htrack h1L h2L v₁ v₂ hv₁ hv₂ P c hc x₁ x₂ hx₁ hx₂
  obtain ⟨U, hLU, α, hrest⟩ := exists_nerve_extension oB oE hor hL P d c hc
  have hUtrack : ∀ (b : B) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → H.val (b, t) = 0 → b ∈ U := by
    intro b t ht hbt
    exact hLU b (htrack (b, t) ht hbt)
  have hU₁ : ∀ x : ↥(VFC.zeros s₁), x.val ∈ U := fun x => hLU x.val (h1L x.property)
  have hU₂ : ∀ x : ↥(VFC.zeros s₂), x.val ∈ U := fun x => hLU x.val (h2L x.property)
  -- Obtain comparison homomorphisms and open-compact comparisons at both ends.
  have hED₁ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.proved
      ℚ B n r E ι₁ s₁ A₁ D₁.O D₁.θ D₁.hst d hdr
  have hED₂ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.proved
      ℚ B n r E ι₂ s₂ A₂ D₂.O D₂.θ D₂.hst d hdr
  obtain ⟨ψ₁, hψ₁⟩ := (hED₁.1 U hU₁).1
  obtain ⟨Φ₁, hΦ₁⟩ := hED₁.2.1
  obtain ⟨ψ₂, hψ₂⟩ := (hED₂.1 U hU₂).1
  obtain ⟨Φ₂, hΦ₂⟩ := hED₂.2.1
  have hr₁ := hrest s₁ A₁ D₁ h1L hU₁ ψ₁ Φ₁ hψ₁ hΦ₁ ((n : ℤ) - r) hq x₁ hx₁
  have hr₂ := hrest s₂ A₂ D₂ h2L hU₂ ψ₂ Φ₂ hψ₂ hΦ₂ ((n : ℤ) - r) hq x₂ hx₂
  have hhtpy :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.proved
      ℚ B n r E ι₁ s₁ A₁ s₂ H hH0 hH1 hK ι₂ A₂ D₁.l
      D₁.O D₁.θ D₁.e D₂.O D₂.θ D₂.e
      D₁.hst D₁.hcf D₁.hci D₂.hst D₂.hcf D₂.hci
      D₁.h' D₂.h' v₁ v₂ hv₁ hv₂ d hdr U hUtrack hU₁ hU₂
      ψ₁ ψ₂ Φ₁ Φ₂ hψ₁ hψ₂ hΦ₁ hΦ₂ α _ _ _ _ hr₁ hr₂
      (castCompactCechH_heq' D₁.O rfl hq _) (castCompactCechH_heq' D₂.O rfl hq _)
  exact hhtpy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
