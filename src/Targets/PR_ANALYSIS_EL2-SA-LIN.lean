import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-LIN** · SectionAlgebra（reframe 的节代数：相容性与表示）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_SectionAlgebra :
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S) {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (hcoc : ∀ (a : A) (b b' : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (R.chart b).source → x ∈ (R.chart b').source → U.trans b b' x * M a b x = M a b' x) (hm : ∀ b b', MeasurableSet ((R.chart b).symm.trans (R.chart b')).source),
      IsCompatibleFamily R U (reframe R M q s)) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (q : Selector S) {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (hcoc : ∀ (a a' : A) (b : B) (x : Surf), x ∈ (S.chart a).source → x ∈ (S.chart a').source → x ∈ (R.chart b).source → M a' b x * T.trans a a' x = M a b x) (hm : ∀ a b, MeasurableSet ((S.chart a).symm.trans (R.chart b)).source),
      Represents S R M s (reframe R M q s)) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (M : ChangeMatrix Surf A B ι) {s s' : SectionFamily A ι} {t : SectionFamily B ι} (h : Represents S R M s t) (hs : SameSectionAE S s s'),
      Represents S R M s' t) := ⟨reframe_compatible, reframe_represents, represents_congr_left⟩
