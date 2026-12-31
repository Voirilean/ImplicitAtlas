import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual

/-! Split interface for `LinearNeckBound` (Pardon, Lemma B.6.2, equation (B.6.3) on necks). -/
noncomputable section
open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck

local instance linNeckSpecModTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance linNeckSpecZTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-- Inclusion of a unit disk into either branch of the standard nodal model `z₁ z₂ = 0`. -/
def inc (b : Bool) (z : ℂ) : ℂ × ℂ :=
  if b then (z, 0) else (0, z)

/-- Smoothness of the central map (in tubular log coordinates) and parallel-transported
kernel field on both unit-disk branches of node `j`. -/
def NodeBranchSmoothAt {I : Context} (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) : Prop :=
  letI := I.J.ac.manifold
  ∀ b : Bool,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : ℂ => g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b z))))
      (Metric.ball (0 : ℂ) 1) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : ℂ =>
        g.tube.pt (g.u 0 (g.c.pair 0 j (inc b z))) (g.node j)
          (w.fld 0 x.val (g.c.pair 0 j (inc b z))))
      (Metric.ball (0 : ℂ) 1)

/-- 1. When node `j` is retained (`p.1 j = 0`), the linearized residual vanishes on both ends. -/
def RetainedNodeZero : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j = 0 → ∀ b : ℝ,
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (kernelDefect w p x) j) 0 b →
      b = 0

/-- 2. Smoothness of the central map and kernel field on both nodal branches. -/
def NodeBranchSmooth : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    NodeBranchSmoothAt g w x j

/-- 3. On smoothed necks (`p.1 j ≠ 0`), the linearized residual and its covariant jets are
supported in the two cutoff transition bands `[S - 1, S] ∪ [5S, 5S + 1]` and decay as `O(e^{-2S})`. -/
def FiniteNeckBandDecay : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    NodeBranchSmoothAt g w x j →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j ≠ 0 →
      let S := length (p.1 j)
      let f := g.neckForm p (kernelDefect w p x) j true
      ∀ G : List (Fin 2) → PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ,
        HasCovJet (PieceKind.bubbleNeck S).region.strip 0 (g.D.k - 1) f G →
        ∀ᵐ y ∂(MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period),
          (y 1 ∉ Set.Icc (S - 1) S ∪ Set.Icc (5 * S) (5 * S + 1) →
            f y = 0 ∧ ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 → G w y = 0) ∧
          frameNormSq (f y) ≤ C * Real.exp (-2 * S) ∧
          ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
            frameNormSq (G w y) ≤ C * Real.exp (-2 * S)

/-- 4. Pure analytic weighted integral bound on a bubble neck for jets supported in the two
transition bands `[S - 1, S] ∪ [5S, 5S + 1]`. -/
def FiniteNeckIntegralBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ) (δ : ℝ), 0 < δ → δ < 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S C : ℝ), 4 < S → 0 ≤ C →
      ∀ (f : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (b : ℝ),
        HasCovJet (PieceKind.bubbleNeck S).region.strip 0 k f G →
        HasWeightedNormSq (MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period)
          k δ (PieceKind.bubbleNeck S).region.distance (frameNormSq (0 : ι → ℝ))
          (pieceJets 0 f G) b →
        (∀ᵐ y ∂(MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period),
          (y 1 ∉ Set.Icc (S - 1) S ∪ Set.Icc (5 * S) (5 * S + 1) →
            f y = 0 ∧ ∀ w : List (Fin 2), w.length ≤ k → G w y = 0) ∧
          frameNormSq (f y) ≤ C * Real.exp (-2 * S) ∧
          ∀ w : List (Fin 2), w.length ≤ k → frameNormSq (G w y) ≤ C * Real.exp (-2 * S)) →
        b ≤ K * C * Real.exp (-2 * (1 - δ) * S)

end ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck
end
