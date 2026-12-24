import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-REP** · ReframeTransport（Transport 的 Descends / Represents 义务）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_ReframeTransport :
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) {s : SectionFamily A ι} {t : SectionFamily B ι},
      Represents S R M s t ↔ Represents R S N t s) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (q : Selector S),
      Descends T U k p (reframe R M q)) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (q : Selector S) {s : SectionFamily A ι} (hs : s ∈ sobolevSections S T k p),
      Represents S R M s (reframe R M q s) ∧ Represents R S N (reframe R M q s) s ∧ ∀ t ∈ sobolevSections R U k p, Represents S R M s t ↔ SameSectionAE R (reframe R M q s) t) := ⟨represents_coords, reframe_descends, reframe_transport⟩
