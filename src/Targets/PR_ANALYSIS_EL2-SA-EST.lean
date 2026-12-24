import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-EST** · ReframeBound（reframe 的一致范数界）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_ReframeBound :
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p),
      ∃ C : ℝ, 0 < C ∧ ∀ (q : Selector S) (s : SectionFamily A ι), s ∈ sobolevSections S T k p → sobolevNorm R k p (reframe R M q s) ≤ C * sobolevNorm S k p s) := reframe_bound
