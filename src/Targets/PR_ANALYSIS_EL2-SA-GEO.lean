import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open Topology

variable {Surf A B ι : Type*} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
  [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-GEO** · ChartGeometry（两套光滑规范化 atlas 之间的换图几何）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SA_ChartGeometry :
    (∀ {S : ChartSystem Surf A} {R : ChartSystem Surf B} {a : A} {b : B} (h : IsSmoothChange S R a b),
      IsSmoothChange R S b a) ∧
    (∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (a b : A),
      IsSmoothChange S S a b) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (a : A) (b : B) {y : PlaneCoord} (hy : y ∈ ((S.chart a).symm.trans (R.chart b)).source),
      S.chart a ((R.chart b).symm (R.chart b ((S.chart a).symm y))) = y ∧ R.chart b ((S.chart a).symm y) ∈ ((R.chart b).symm.trans (S.chart a)).source) ∧
    (∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B) (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) (a : A) (b : B),
      IsOpen ((S.chart a).symm.trans (R.chart b)).source) ∧
    (∀ (S : ChartSystem Surf A) (a : A) {y : PlaneCoord} (hy : y ∈ (S.chart a).target),
      ∃ b : A, y ∈ ((S.chart a).symm.trans (S.chart b)).source ∧ S.chart b ((S.chart a).symm y) ∈ S.core b) ∧
    (∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B) (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) {a : A} {b : B} (h : IsSmoothChange S R a b) (O : Set PlaneCoord) (hO : IsOpen O) (hOsub : O ⊆ ((S.chart a).symm.trans (R.chart b)).source),
      HasSmoothChartInverse O (fun y => R.chart b ((S.chart a).symm y))) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) {a : A} {b : B} (h : IsSmoothChange S R a b) {α : Type*} (V W : Set PlaneCoord) (hW : IsOpen W) (hWsub : W ⊆ ((S.chart a).symm.trans (R.chart b)).source) (hm : Set.MapsTo (fun y => R.chart b ((S.chart a).symm y)) W V) (f g : PlaneCoord → α) (hfg : f =ᵐ[volume.restrict V] g),
      (fun y => f (R.chart b ((S.chart a).symm y))) =ᵐ[volume.restrict W] (fun y => g (R.chart b ((S.chart a).symm y)))) ∧
    (∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T) (R : ChartSystem Surf B) (U : BundleCocycle R ι) (hR : SmoothNormalizedAtlas R U) (a : A) (b : B),
      IsOpen (coreChangeSet S R a b)) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) (b : B),
      (R.chart b).target ⊆ ⋃ a, coreChangeSet S R a b) ∧
    (∀ (S : ChartSystem Surf A) (R : ChartSystem Surf B) {a : A} {b : B} (h : IsSmoothChange S R a b) (M : A → B → Surf → Matrix ι ι ℝ) (hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M a b ((S.chart a).symm y) i j) ((S.chart a).symm.trans (R.chart b)).source) (r : ℕ),
      ContDiffOn ℝ r (fun z i j => M a b ((R.chart b).symm z) i j) ((R.chart b).symm.trans (S.chart a)).source) ∧
    (∀ {κ : Type*} [Fintype κ] (V : Set PlaneCoord) (hV : IsOpen V) (W : κ → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (K : Set PlaneCoord) (hK : IsCompact K) (hKV : K ⊆ V) (hcov : K ⊆ ⋃ i, W i),
      ∃ (n : ℕ) (Bv : Fin n → Set PlaneCoord) (a : Fin n → κ), (∀ j, IsOpen (Bv j) ∧ IsCompact (closure (Bv j)) ∧ closure (Bv j) ⊆ V ∩ W (a j)) ∧ K ⊆ ⋃ j, Bv j) ∧
    (∀ {κ : Type*} [Fintype κ] {α : Type*} (U : Set PlaneCoord) (W : κ → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) (f g : PlaneCoord → α) (h : ∀ i, f =ᵐ[volume.restrict (W i)] g),
      f =ᵐ[volume.restrict U] g) := ⟨isSmoothChange_swap, isSmoothChange_self, chartChange_inv, isOpen_changeDomain, exists_changeIntoCore, change_hasSmoothChartInverse, change_ae, isOpen_coreChangeSet, target_subset_iUnion_coreChangeSet, smooth_matrix_change, exists_ball_refinement, ae_of_ae_of_cover⟩
