import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-RFR** · ReframeLocal（reframe 的局部 Sobolev 性）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_ReframeLocal :
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (q : Selector S) {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (a : A) (b : B),
      reframe R M q s b =ᵐ[volume.restrict ((R.chart b).symm.trans (S.chart a)).source] (fun z => (M a b ((R.chart b).symm z)).mulVec (s a (S.chart a ((R.chart b).symm z))))) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (q : Selector S) {s t : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (ht : IsCompatibleFamily S T t) (hst : SameSectionAE S s t),
      SameSectionAE R (reframe R M q s) (reframe R M q t)) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (q : Selector S) {s : SectionFamily A ι} (hs : s ∈ sobolevSections S T k p) (b : B),
      IsChartSobolevLocVec (R.chart b).target k p (reframe R M q s b)) := ⟨reframe_ae, reframe_sameSectionAE, reframeLocalOnTargets⟩
