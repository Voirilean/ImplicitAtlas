import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-JSQ** · JointlySmoothFacts（联合光滑性的直接推论）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_JointlySmoothFacts :
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (r : ℕ),
      ∀ a b : A ⊕ B, ContDiffOn ℝ r (fun y => unionChart S R b ((unionChart S R a).symm y)) ((unionChart S R a).symm.trans (unionChart S R b)).source) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (r : ℕ),
      ∀ a : A, ∀ b : B, ContDiffOn ℝ r (fun y i j => M a b ((S.chart a).symm y) i j) ((S.chart a).symm.trans (R.chart b)).source) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B),
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.IsSmoothChange S R a b) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N),
      JointlySmooth U T N M) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a a' : A) (b : B) {x : Surf} (ha : x ∈ (S.chart a).source) (ha' : x ∈ (S.chart a').source) (hb : x ∈ (R.chart b).source),
      M a' b x * T.trans a a' x = M a b x) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b b' : B) {x : Surf} (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source) (hb' : x ∈ (R.chart b').source),
      U.trans b b' x * M a b x = M a b' x) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B) {x : Surf} (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source),
      N b a x * M a b x = 1) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B) {x : Surf} (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source),
      M a b x * N b a x = 1) := ⟨jointlySmooth_change, jointlySmooth_matrix, isSmoothChange_of_jointlySmooth, jointlySmooth_swap, cocycle_left, cocycle_right, inverse_left, inverse_right⟩
