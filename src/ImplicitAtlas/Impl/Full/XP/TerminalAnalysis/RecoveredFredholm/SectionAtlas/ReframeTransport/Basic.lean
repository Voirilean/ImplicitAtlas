import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra.Basic

/-!
# `reframe` descends to Sobolev classes and represents the original section

Pardon, arXiv:1309.2370v6, §B.4 (Def. B.4.1) and Remark C.4.2: the Sobolev sections of a bundle
on the normalization do not depend on the chosen charts and trivializations.  Here the passage
from one smooth normalized atlas to another is assembled: agreement of two families of local
expressions on the overlaps is symmetric, and the re-expression `reframe` preserves the Sobolev
sections and their classes and is the only representative of a section in the second atlas.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.SectionAlgebra
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
  [DecidableEq ι]

/-- Agreement of `s` and `t` on the overlaps, read in the coordinates of the second atlas. -/
theorem represents_pull (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (h : JointlySmooth T U M N) {s : SectionFamily A ι} {t : SectionFamily B ι}
    (hst : Represents S R M s t) (a : A) (b : B) :
    t b =ᵐ[volume.restrict ((R.chart b).symm.trans (S.chart a)).source]
      (fun z => (M a b ((R.chart b).symm z)).mulVec (s a (S.chart a ((R.chart b).symm z)))) := by
  have hD : IsOpen ((R.chart b).symm.trans (S.chart a)).source :=
    isOpen_changeDomain R U hR S T hS b a
  have hsm : IsSmoothChange R S b a :=
    isSmoothChange_swap (isSmoothChange_of_jointlySmooth S R T U M N h a b)
  have hmaps : Set.MapsTo (fun z => S.chart a ((R.chart b).symm z))
      ((R.chart b).symm.trans (S.chart a)).source ((S.chart a).symm.trans (R.chart b)).source :=
    fun z hz => (chartChange_inv R S b a hz).2
  have hpull := change_ae R S hsm ((S.chart a).symm.trans (R.chart b)).source
    ((R.chart b).symm.trans (S.chart a)).source hD Set.Subset.rfl hmaps
    (fun y => t b (R.chart b ((S.chart a).symm y)))
    (fun y => (M a b ((S.chart a).symm y)).mulVec (s a y)) (hst a b)
  filter_upwards [hpull, ae_restrict_mem hD.measurableSet] with z hz hmem
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hmem
  have hx : (S.chart a).symm (S.chart a ((R.chart b).symm z)) = (R.chart b).symm z :=
    (S.chart a).left_inv hmem.2
  have hz' : R.chart b ((R.chart b).symm z) = z := (R.chart b).right_inv hmem.1
  simpa only [hx, hz'] using hz

theorem represents_symm (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (h : JointlySmooth T U M N) {s : SectionFamily A ι} {t : SectionFamily B ι}
    (hst : Represents S R M s t) : Represents R S N t s := by
  intro b a
  have hD : IsOpen ((R.chart b).symm.trans (S.chart a)).source :=
    isOpen_changeDomain R U hR S T hS b a
  filter_upwards [represents_pull S R T U hS hR M N h hst a b,
    ae_restrict_mem hD.measurableSet] with z hz hmem
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hmem
  rw [hz, Matrix.mulVec_mulVec,
    inverse_left S R T U M N h a b hmem.2 ((R.chart b).map_target hmem.1), Matrix.one_mulVec]

theorem represents_coords (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (h : JointlySmooth T U M N) {s : SectionFamily A ι} {t : SectionFamily B ι} :
    Represents S R M s t ↔ Represents R S N t s :=
  ⟨represents_symm S R T U hS hR M N h,
    represents_symm R S U T hR hS N M (jointlySmooth_swap S R T U M N h)⟩

theorem reframe_descends (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (q : Selector S) :
    Descends T U k p (reframe R M q) := by
  refine ⟨fun s => ⟨?_, fun b i => ?_⟩,
    fun s t hst => reframe_sameSectionAE S R T U hS hR M N h q s.property.1 t.property.1 hst⟩
  · exact reframe_compatible S R T U M q s.property.1
      (fun a b b' x ha hb hb' => cocycle_right S R T U M N h a b b' ha hb hb')
      (fun b b' => (isOpen_changeDomain R U hR R U hR b b').measurableSet)
  · exact reframeLocalOnTargets S R T U hS hR M N h k p hp q s.property b i (R.core b)
      (R.isOpen_core b) (R.relCompact_core b)

theorem reframe_transport (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (hS : SmoothNormalizedAtlas S T)
    (hR : SmoothNormalizedAtlas R U) (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (h : JointlySmooth T U M N) (k : ℕ) (p : ℝ≥0∞) (_hp : IsSobolevExponent p) (q : Selector S)
    {s : SectionFamily A ι} (hs : s ∈ sobolevSections S T k p) :
    Represents S R M s (reframe R M q s) ∧ Represents R S N (reframe R M q s) s ∧
      ∀ t ∈ sobolevSections R U k p, Represents S R M s t ↔ SameSectionAE R (reframe R M q s) t := by
  have hrep : Represents S R M s (reframe R M q s) :=
    reframe_represents S R T U M q hs.1
      (fun a a' b x ha ha' hb => cocycle_left S R T U M N h a a' b ha ha' hb)
      (fun a b => (isOpen_changeDomain S T hS R U hR a b).measurableSet)
  refine ⟨hrep, represents_symm S R T U hS hR M N h hrep, fun t _ => ⟨fun hst b => ?_, ?_⟩⟩
  · refine ae_of_ae_of_cover (R.chart b).target
      (fun a => ((R.chart b).symm.trans (S.chart a)).source)
      (fun a => isOpen_changeDomain R U hR S T hS b a) (fun z hz => ?_) _ _ fun a => ?_
    · obtain ⟨a, ha⟩ := S.cover ((R.chart b).symm z)
      refine Set.mem_iUnion.2 ⟨a, ?_⟩
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact ⟨hz, ha⟩
    · exact (reframe_ae S R T U hS hR M N h q hs.1 a b).trans
        (represents_pull S R T U hS hR M N h hst a b).symm
  · intro hst a b
    have hD : IsOpen ((S.chart a).symm.trans (R.chart b)).source :=
      isOpen_changeDomain S T hS R U hR a b
    have hmaps : Set.MapsTo (fun y => R.chart b ((S.chart a).symm y))
        ((S.chart a).symm.trans (R.chart b)).source (R.chart b).target := by
      intro y hy
      rw [PartialEquiv.trans_source] at hy
      exact (R.chart b).map_source hy.2
    have hpull := change_ae S R (isSmoothChange_of_jointlySmooth S R T U M N h a b)
      (R.chart b).target ((S.chart a).symm.trans (R.chart b)).source hD Set.Subset.rfl hmaps
      (reframe R M q s b) (t b) (hst b)
    filter_upwards [hrep a b, hpull] with y h1 h2
    rw [← h2, h1]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeTransport

end
