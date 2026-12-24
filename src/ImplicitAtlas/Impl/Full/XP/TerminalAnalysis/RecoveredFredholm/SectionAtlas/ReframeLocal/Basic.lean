import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts.Basic

/-!
# The re-expression of a section in another atlas is locally Sobolev

Pardon, arXiv:1309.2370v6, §B.4 and Remark C.4.2.  In the charts of a second smooth normalized
atlas the local expressions of a Sobolev section are again locally Sobolev; this is the
qualitative half of the independence of the Sobolev spaces from the choice of trivializations.
No norm estimate is made here.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
  [DecidableEq ι]

/-- In the coordinates of a target chart, `reframe` is almost everywhere given by the change of
frames from any single source chart, whatever the selector. -/
theorem reframe_ae (S : ChartSystem Surf A) (R : ChartSystem Surf B) (T : BundleCocycle S ι)
    (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T) (hR : SmoothNormalizedAtlas R U)
    (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N)
    (q : Selector S) {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (a : A) (b : B) :
    reframe R M q s b =ᵐ[volume.restrict ((R.chart b).symm.trans (S.chart a)).source]
      (fun z => (M a b ((R.chart b).symm z)).mulVec (s a (S.chart a ((R.chart b).symm z)))) := by
  have hD : IsOpen ((R.chart b).symm.trans (S.chart a)).source :=
    isOpen_changeDomain R U hR S T hS b a
  have hsm : IsSmoothChange R S b a :=
    isSmoothChange_swap (isSmoothChange_of_jointlySmooth S R T U M N h a b)
  have hsrc : ∀ z ∈ ((R.chart b).symm.trans (S.chart a)).source,
      z ∈ (R.chart b).target ∧ (R.chart b).symm z ∈ (S.chart a).source := by
    intro z hz
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hz
    exact hz
  have key : ∀ a' : A, ∀ᵐ z ∂(volume.restrict ((R.chart b).symm.trans (S.chart a)).source),
      (R.chart b).symm z ∈ (S.chart a').source →
        s a' (S.chart a' ((R.chart b).symm z)) =
          (T.trans a a' ((R.chart b).symm z)).mulVec
            (s a (S.chart a ((R.chart b).symm z))) := by
    intro a'
    have hW : IsOpen (((R.chart b).symm.trans (S.chart a)).source ∩
        (R.chart b).symm ⁻¹' (S.chart a').source) :=
      ((hR.1 b).2.2.mono fun z hz => (hsrc z hz).1).isOpen_inter_preimage hD (hS.1 a').1
    have hcomp : (fun y => s a' (S.chart a' ((S.chart a).symm y)))
        =ᵐ[volume.restrict ((S.chart a).symm.trans (S.chart a')).source]
          (fun y => (T.trans a a' ((S.chart a).symm y)).mulVec (s a y)) := hs a a'
    have hchg := change_ae R S hsm ((S.chart a).symm.trans (S.chart a')).source
      (((R.chart b).symm.trans (S.chart a)).source ∩
        (R.chart b).symm ⁻¹' (S.chart a').source) hW Set.inter_subset_left
      (fun z hz => by
        have hx := (hsrc z hz.1).2
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
        refine ⟨(S.chart a).map_source hx, ?_⟩
        rw [Set.mem_preimage, (S.chart a).left_inv hx]
        exact hz.2)
      _ _ hcomp
    have h2 := ae_restrict_of_ae (s := ((R.chart b).symm.trans (S.chart a)).source)
      ((ae_restrict_iff' hW.measurableSet).1 hchg)
    filter_upwards [h2, ae_restrict_mem hD.measurableSet] with z hz hzD hz'
    have e := hz ⟨hzD, hz'⟩
    simp only [(S.chart a).left_inv (hsrc z hzD).2] at e
    exact e
  filter_upwards [Filter.eventually_all.2 key, ae_restrict_mem hD.measurableSet] with z hz hzD
  have hx := hsrc z hzD
  have hq := (q ((R.chart b).symm z)).2
  change (M (q ((R.chart b).symm z)).val b ((R.chart b).symm z)).mulVec
    (s (q ((R.chart b).symm z)).val
      (S.chart (q ((R.chart b).symm z)).val ((R.chart b).symm z))) = _
  rw [hz _ hq, Matrix.mulVec_mulVec,
    cocycle_left S R T U M N h a _ b hx.2 hq ((R.chart b).map_target hx.1)]

/-- `reframe` respects almost everywhere equality of compatible families. -/
theorem reframe_sameSectionAE (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (q : Selector S)
    {s t : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (ht : IsCompatibleFamily S T t)
    (hst : SameSectionAE S s t) : SameSectionAE R (reframe R M q s) (reframe R M q t) := by
  intro b
  refine ae_of_ae_of_cover (R.chart b).target
    (fun a => ((R.chart b).symm.trans (S.chart a)).source)
    (fun a => isOpen_changeDomain R U hR S T hS b a) (fun z hz => ?_) _ _ fun a => ?_
  · obtain ⟨a, ha⟩ := S.cover ((R.chart b).symm z)
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, ha⟩
  · have hD := isOpen_changeDomain R U hR S T hS b a
    have hsm : IsSmoothChange R S b a :=
      isSmoothChange_swap (isSmoothChange_of_jointlySmooth S R T U M N h a b)
    have hchg := change_ae R S hsm (S.chart a).target
      ((R.chart b).symm.trans (S.chart a)).source hD subset_rfl
      (fun z hz => by
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hz
        exact (S.chart a).map_source hz.2)
      _ _ (hst a)
    filter_upwards [reframe_ae S R T U hS hR M N h q hs a b,
      reframe_ae S R T U hS hR M N h q ht a b, hchg] with z h1 h2 h3
    rw [h1, h2]
    exact congrArg _ h3

/-- The re-expression of a Sobolev section is locally Sobolev on every target chart. -/
theorem reframeLocalOnTargets (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (q : Selector S) {s : SectionFamily A ι}
    (hs : s ∈ sobolevSections S T k p) (b : B) :
    IsChartSobolevLocVec (R.chart b).target k p (reframe R M q s b) := by
  intro i V hV hVrel
  obtain ⟨n, Bv, a, hBv, hcov⟩ := exists_ball_refinement (R.chart b).target (R.isOpen_target b)
    (fun a => coreChangeSet S R a b) (fun a => isOpen_coreChangeSet S T hS R U hR a b)
    (closure V) hVrel.1 hVrel.2 (hVrel.2.trans (target_subset_iUnion_coreChangeSet S R b))
  have hΩsub : ∀ j, coreChangeSet S R (a j) b ⊆
      ((R.chart b).symm.trans (S.chart (a j))).source := by
    intro j y hy
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hy.1, hy.2.1⟩
  have hsm := fun j => isSmoothChange_of_jointlySmooth S R T U M N h (a j) b
  refine (localPieces (ι := ι) (κ := Fin n) k p hp V hV
    (fun j => coreChangeSet S R (a j) b)
    (fun j => isOpen_coreChangeSet S T hS R U hR (a j) b)
    (fun j z => S.chart (a j) ((R.chart b).symm z))
    (fun j r => ((hsm j).inv_smooth r).mono (hΩsub j))
    (fun j => change_hasSmoothChartInverse R U hR S T hS (isSmoothChange_swap (hsm j)) _
      (isOpen_coreChangeSet S T hS R U hR (a j) b) (hΩsub j))
    (fun j => S.core (a j)) (fun j => S.isOpen_core (a j)) (fun j z hz => hz.2.2)
    Bv (fun j => ⟨(hBv j).1, (hBv j).2.1, (hBv j).2.2.trans Set.inter_subset_right⟩)
    (fun j z => M (a j) b ((R.chart b).symm z))
    (fun j r => (smooth_matrix_change S R (hsm j) M
      (fun r => jointlySmooth_matrix S R T U M N h r (a j) b) r).mono (hΩsub j))
    (fun j => s (a j)) (fun j => hs.2 (a j)) (reframe R M q s b) (fun j i' => ?_)
    (subset_closure.trans hcov)).1 i
  have hsub : Bv j ⊆ ((R.chart b).symm.trans (S.chart (a j))).source :=
    subset_closure.trans (((hBv j).2.2.trans Set.inter_subset_right).trans (hΩsub j))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (reframe_ae S R T U hS hR M N h q hs.1 (a j) b)] with z hz
  exact congrFun hz i'

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal
