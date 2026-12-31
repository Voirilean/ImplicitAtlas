import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit

/-!
# Intermediate Specifications for Smooth Divisor Frames (`XT3_GW_REG_NORM_FRAMES`)

Pardon, arXiv:1309.2370v6, Appendix B.4–B.5, Lemma B.5.2, (B.5.8), and the index calculation
after (B.10.5). Decomposes `FrameExistence` into three independent pillars:

1. `HermitianRankReduction`: smooth Hermitian metric and Sard rank reduction splitting a complex
   rank `m + 1` bundle into `m` globally smooth sections plus a complementary smooth complex line
   subbundle `L`.
2. `LineBundleTransverseSection`: a globally smooth section of `L` with finite nondegenerate zero
   set and pairwise disjoint centered holomorphic coordinate discs around the zeros.
3. `LocalDiscNormalForm`: local normal form and negative-index radial rescaling on a disc in `ℂ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

namespace ImplicitAtlas.Full.GW.NodalIndex.FrameParts

/-- Complex scalar multiplication on `ι → ℝ` induced by a fibre complex structure matrix `M`
satisfying `M * M = -1`. -/
def cSmul {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : ℂ) (x : ι → ℝ) :
    ι → ℝ :=
  c.re • x + c.im • M.mulVec x

/-- A globally smooth `B.T`-compatible section of a `CompactNormalizedBundle`. -/
structure SmoothSection (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) where
  val : A → Γ.N → (ι → ℝ)
  compat : ∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
    val b z = Matrix.mulVec (B.T.trans a b z) (val a z)
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun y => val a ((B.S.chart a).symm y)) (B.S.chart a).target

/-- A smooth `B.J`-invariant complex rank-1 (real rank-2) subbundle of `B`, represented by its
globally smooth `B.T`-compatible projection `proj`. -/
structure SmoothLineSubbundle (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] (B : CompactNormalizedBundle Γ.N A ι) where
  proj : A → Γ.N → Matrix ι ι ℝ
  compat : ∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
    proj b z * B.T.trans a b z = B.T.trans a b z * proj a z
  idem : ∀ a z, z ∈ (B.S.chart a).source → proj a z * proj a z = proj a z
  commJ : ∀ a z, z ∈ (B.S.chart a).source →
    proj a z * B.J.J a (B.S.chart a z) = B.J.J a (B.S.chart a z) * proj a z
  smooth : ∀ a, ContDiffOn ℝ ∞
    (fun y => fun i j => proj a ((B.S.chart a).symm y) i j) (B.S.chart a).target
  rank_two : ∀ a z, z ∈ (B.S.chart a).source →
    Module.finrank ℝ (LinearMap.range (proj a z).mulVecLin) = 2

/-- Pillar 1 (Pardon B.5.2): smooth Hermitian metric and Sard rank reduction split any complex
rank `m + 1` bundle `B` into `m` globally smooth sections and a complementary smooth complex
line subbundle `L`. -/
def HermitianRankReduction : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ m : ℕ, Module.finrank ℝ (ι → ℝ) = 2 * (m + 1) →
      ∃ (s : Fin m → SmoothSection Γ B) (L : SmoothLineSubbundle Γ B),
        ∀ (a : A) (z : Γ.N), z ∈ (B.S.chart a).source →
          (∀ j : Fin m, (L.proj a z).mulVec ((s j).val a z) = 0) ∧
          (∀ (c : Fin m → ℂ) (w : ι → ℝ),
            (L.proj a z).mulVec w = w →
            (∑ j : Fin m, cSmul (B.J.J a (B.S.chart a z)) (c j) ((s j).val a z)) + w = 0 →
            c = 0 ∧ w = 0)

/-- Pillar 2 (Pardon B.5.2): every smooth complex line subbundle `L` admits a globally smooth
section `σ` with finite nondegenerate zero set `Z` and pairwise disjoint centered holomorphic
coordinate discs around the zeros. -/
def LineBundleTransverseSection : Prop :=
  ∀ (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι), HolomorphicCharts Γ B →
    ∀ (L : SmoothLineSubbundle Γ B),
      ∃ (σ : SmoothSection Γ B) (Z : Set Γ.N),
        Z.Finite ∧
        (∀ a z, z ∈ (B.S.chart a).source → (L.proj a z).mulVec (σ.val a z) = σ.val a z) ∧
        (∀ a z, z ∈ (B.S.chart a).source → (σ.val a z = 0 ↔ z ∈ Z)) ∧
        ∃ (a₀ : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → A)
          (R : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℝ)
          (u : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → Piece ℂ K → (ι → ℝ))
          (f : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℂ → ℂ),
          (∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : p.val ∈ Z),
            0 < R p hp ∧
            Metric.ball (chartAt ℂ p p) (R p hp) ⊆ (chartAt ℂ p).target ∧
            let V : Set (Piece ℂ K) :=
              (chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (R p hp)
            (∀ q ∈ V, q.val ∈ (B.S.chart (a₀ p hp)).source) ∧
            (∀ q ∈ V, q.val ∈ Z → q = p) ∧
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (u p hp) V ∧
            (∀ q ∈ V, (L.proj (a₀ p hp) q.val).mulVec (u p hp q) = u p hp q ∧ u p hp q ≠ 0) ∧
            ContDiffOn ℝ ∞ (f p hp) (Metric.ball 0 (R p hp)) ∧
            f p hp 0 = 0 ∧
            (∀ t ∈ Metric.ball 0 (R p hp), t ≠ 0 → f p hp t ≠ 0) ∧
            Function.Bijective (fderiv ℝ (f p hp) 0) ∧
            (∀ q ∈ V, σ.val (a₀ p hp) q.val =
              cSmul (B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) q.val))
                (f p hp (chartAt ℂ p q - chartAt ℂ p p)) (u p hp q))) ∧
          (∀ (K : ConnectedComponents Γ.N) (p₁ p₂ : Piece ℂ K)
            (hp₁ : p₁.val ∈ Z) (hp₂ : p₂.val ∈ Z), p₁ ≠ p₂ →
            Disjoint
              ((chartAt ℂ p₁).source ∩ (chartAt ℂ p₁) ⁻¹' Metric.ball (chartAt ℂ p₁ p₁) (R p₁ hp₁))
              ((chartAt ℂ p₂).source ∩ (chartAt ℂ p₂) ⁻¹' Metric.ball (chartAt ℂ p₂ p₂) (R p₂ hp₂)))

/-- Pillar 3 (Pardon B.5.2): local normal form and negative-index radial rescaling for a
nondegenerate isolated zero on a disc in `ℂ`. -/
def LocalDiscNormalForm : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (f : ℂ → ℂ),
    ContDiffOn ℝ ∞ f (Metric.ball 0 R) →
    f 0 = 0 →
    (∀ t ∈ Metric.ball 0 R, t ≠ 0 → f t ≠ 0) →
    Function.Bijective (fderiv ℝ f 0) →
    ∃ (k : ℤ) (r₁ r₂ : ℝ) (g : ℂ → ℂ),
      (k = 1 ∨ k = -1) ∧
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < R ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 R \ {0}) ∧
      (∀ t ∈ Metric.ball 0 R, r₂ ≤ ‖t‖ → g t = f t) ∧
      (∀ t ∈ Metric.ball 0 R, t ≠ 0 → g t ≠ 0) ∧
      (∀ t ∈ Metric.ball 0 r₁, t ≠ 0 → g t = t ^ k)

end ImplicitAtlas.Full.GW.NodalIndex.FrameParts
end
