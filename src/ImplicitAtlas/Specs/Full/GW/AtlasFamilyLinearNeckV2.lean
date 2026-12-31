import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeck

/-! Corrected wide-band split interface for `LinearNeckBound` (Pardon (B.6.3) on necks),
with transition bands `[S - 1, S + 1] ∪ [5S - 1, 5S + 1]` matching `pregluedBubbleField`. -/

noncomputable section
open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2

local instance linNeckV2SpecModTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance linNeckV2SpecZTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-- The two transition bands `[S - 1, S + 1] ∪ [5S - 1, 5S + 1]` on a smoothed bubble neck
of length `S` where `pregluedBubbleMap` or `pregluedBubbleField` blends via the cutoff `χ`. -/
def transitionBands (S : ℝ) : Set ℝ :=
  Set.Icc (S - 1) (S + 1) ∪ Set.Icc (5 * S - 1) (5 * S + 1)

/-- 1. On smoothed necks (`p.1 j ≠ 0`), the linearized residual and all covariant jets up to
order `g.D.k - 1` vanish almost everywhere outside `transitionBands S`. -/
def FiniteNeckBandSupport : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j ≠ 0 →
      let S := length (p.1 j)
      let f := g.neckForm p (kernelDefect w p x) j true
      ∀ G : List (Fin 2) → PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ,
        HasCovJet (PieceKind.bubbleNeck S).region.strip 0 (g.D.k - 1) f G →
        ∀ᵐ y ∂(MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period),
          y 1 ∉ transitionBands S →
            f y = 0 ∧ ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → G w y = 0

/-- 2. On smoothed necks (`p.1 j ≠ 0`), assuming `NodeBranchSmoothAt`, the linearized residual
and all covariant jets up to order `g.D.k - 1` satisfy the uniform pointwise squared bound
`O(e^{-2S})` almost everywhere on `transitionBands S`. -/
def FiniteNeckBandPointwiseDecay : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    NodeBranchSmoothAt g w x j →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j ≠ 0 →
      let S := length (p.1 j)
      let f := g.neckForm p (kernelDefect w p x) j true
      ∀ G : List (Fin 2) → PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ,
        HasCovJet (PieceKind.bubbleNeck S).region.strip 0 (g.D.k - 1) f G →
        ∀ᵐ y ∂(MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period),
          y 1 ∈ transitionBands S →
            frameNormSq (f y) ≤ C * Real.exp (-2 * S) ∧
            ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
              frameNormSq (G w y) ≤ C * Real.exp (-2 * S)

end ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
end
