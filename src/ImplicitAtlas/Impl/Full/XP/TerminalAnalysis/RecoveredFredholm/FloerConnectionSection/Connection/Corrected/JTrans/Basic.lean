import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport

def correctedOverlap (F : FloerCylinderInput) (a b : F.target.M) : Set F.target.E :=
  {y | y ∈ (F.localChart a).target ∧ (F.localChart a).symm y ∈ (F.localChart b).source}

def correctedChartMap (F : FloerCylinderInput) (a b : F.target.M) : F.target.E → F.target.E :=
  F.localChart b ∘ (F.localChart a).symm

private theorem from_to (F : FloerCylinderInput) (a : F.target.M) (y : F.target.E)
    (hy : y ∈ (F.localChart a).target) (v : F.target.E) :
    F.fromCoords a y (F.toCoords a ((F.localChart a).symm y) v) = v := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  exact dsymm_dchart (I := F.target.I) a hy v

private theorem to_from (F : FloerCylinderInput) (a : F.target.M) (y : F.target.E)
    (hy : y ∈ (F.localChart a).target) (v : F.target.E) :
    F.toCoords a ((F.localChart a).symm y) (F.fromCoords a y v) = v := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  exact dchart_dsymm (I := F.target.I) a hy v

private theorem complex_sq (F : FloerCylinderInput) (s : ℝ) (a : F.target.M) (y : F.target.E)
    (hy : y ∈ (F.localChart a).target) (w : F.target.E) :
    F.complexAt s a y (F.complexAt s a y w) = -w := by
  simp only [FloerCylinderInput.complexAt, ContinuousLinearMap.comp_apply]
  rw [from_to F a y hy, (F.path.J s).sq, map_neg, to_from F a y hy]

private theorem transition_derivative (F : FloerCylinderInput) (a b : F.target.M)
    (y : F.target.E) (hy : y ∈ correctedOverlap F a b) (v : F.target.E) :
    fderiv ℝ (correctedChartMap F a b) y v =
      F.toCoords b ((F.localChart a).symm y) (F.fromCoords a y v) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  have h1 := mdifferentiableAt_chart (I := F.target.I) b hy.2
  have h2 := (contMDiffAt_chart_symm (I := F.target.I) a hy.1).mdifferentiableAt (by norm_num)
  have h := mfderiv_comp y h1 h2
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

private theorem overlap_open (F : FloerCylinderInput) (a b : F.target.M) :
    IsOpen (correctedOverlap F a b) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h1 := (isOpen_extChartAt_target a).mem_nhds hy.1
  have h2 := (contMDiffAt_chart_symm (I := F.target.I) a hy.1).continuousAt
  have h3 := h2.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hy.2)
  exact Filter.inter_mem h1 h3

private theorem transition_smooth (F : FloerCylinderInput) (a b : F.target.M) :
    ContDiffOn ℝ ∞ (correctedChartMap F a b) (correctedOverlap F a b) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  intro y hy
  have h1 := (contMDiffOn_extChartAt (I := F.target.I) (n := ∞) (x := b)).contMDiffAt
    ((chartAt F.target.B b).open_source.mem_nhds (by simpa only [extChartAt_source] using hy.2))
  have h2 := contMDiffAt_chart_symm (I := F.target.I) a hy.1
  exact ((h1.comp y h2).contDiffAt).contDiffWithinAt

theorem corrected_complex_geometry :
    (∀ (F : FloerCylinderInput) (s : ℝ) (a : F.target.M) (y : F.target.E),
    y ∈ (F.localChart a).target → ∀ w, F.complexAt s a y (F.complexAt s a y w) = -w) ∧
  ∀ (F : FloerCylinderInput) (a b : F.target.M),
    IsOpen (correctedOverlap F a b) ∧
    ContDiffOn ℝ ∞ (correctedChartMap F a b) (correctedOverlap F a b) ∧
    MapsTo (correctedChartMap F a b) (correctedOverlap F a b) (F.localChart b).target ∧
    ∀ (s : ℝ) (y : F.target.E), y ∈ correctedOverlap F a b →
      ∀ w : F.target.E,
        (fderiv ℝ (correctedChartMap F a b) y) (F.complexAt s a y w) =
          F.complexAt s b (correctedChartMap F a b y) (fderiv ℝ (correctedChartMap F a b) y w) := by
  refine ⟨complex_sq, fun F a b => ⟨overlap_open F a b, transition_smooth F a b, ?_, ?_⟩⟩
  · intro y hy
    exact (F.localChart b).map_source hy.2
  · intro s y hy w
    have hz : correctedChartMap F a b y ∈ (F.localChart b).target :=
      (F.localChart b).map_source hy.2
    have hx : (F.localChart b).symm (correctedChartMap F a b y) =
        (F.localChart a).symm y := (F.localChart b).left_inv hy.2
    simp only [transition_derivative F a b y hy, FloerCylinderInput.complexAt,
      ContinuousLinearMap.comp_apply]
    rw [from_to F a y hy.1]
    have h : F.fromCoords b (correctedChartMap F a b y)
        (F.toCoords b ((F.localChart a).symm y) (F.fromCoords a y w)) =
      F.fromCoords a y w := by
      have hh := from_to F b (correctedChartMap F a b y) hz (F.fromCoords a y w)
      rw [hx] at hh
      exact hh
    rw [h, hx]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
