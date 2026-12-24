import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-LOC** · LocalTargets（FullTargets：局部表达式在整个 chart target 上局部 Sobolev）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_LocalTargets :
    (∀ {κ : Type} [Fintype κ] (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (U : Set PlaneCoord) (hU : IsOpen U) (Ω : κ → Set PlaneCoord) (hΩ : ∀ j, IsOpen (Ω j)) (Φ : κ → PlaneCoord → PlaneCoord) (hΦ : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j)) (hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j)) (V' : κ → Set PlaneCoord) (hV' : ∀ j, IsOpen (V' j)) (hm : ∀ j, Set.MapsTo (Φ j) (Ω j) (V' j)) (Bv : κ → Set PlaneCoord) (hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j)) (M : κ → PlaneCoord → Matrix ι ι ℝ) (hM : ∀ j (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j)) (f : κ → PlaneCoord → ι → ℝ) (hf : ∀ j, IsChartSobolevVec (V' j) k p (f j)) (g : PlaneCoord → ι → ℝ) (hag : ∀ (j : κ) (i : ι), (fun z => g z i) =ᵐ[volume.restrict (Bv j)] (fun z => (M j z).mulVec (f j (Φ j z)) i)) (hcov : U ⊆ ⋃ j, Bv j),
      IsChartSobolevVec U k p g ∧ ∃ C : ℝ, 0 < C ∧ chartSobolevNormVec U k p g ≤ C * ∑ j, chartSobolevNormVec (V' j) k p (f j)) ∧
    (∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) {s : SectionFamily A ι} (hs : s ∈ sobolevSections S T k p) (a : A),
      IsChartSobolevLocVec (S.chart a).target k p (s a)) := ⟨localPieces, sectionsLocalOnTargets⟩
