import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JTrans.Basic

noncomputable section
set_option maxHeartbeats 800000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

/-- At a point of the chart target the coordinate almost complex structure is smooth in the
point, for a fixed axial parameter. -/
private theorem complexAt_contDiffAt (F : FloerCylinderInput) (s : ℝ) (a : F.target.M)
    (y : F.target.E) (hy : y ∈ (F.localChart a).target) :
    ContDiffAt ℝ ∞ (F.complexAt s a) y := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  have hU : IsOpen (F.localChart a).target := isOpen_extChartAt_target a
  have h := (corrected_complex_joint_smooth F a).contDiffAt
    ((isOpen_univ.prod hU).mem_nhds (x := (s, y)) ⟨mem_univ _, hy⟩)
  exact h.comp y (contDiffAt_const.prod contDiffAt_id)

/-- Differentiating the intertwining identity `Df J_a = J_b(f) Df` on the overlap. -/
theorem corrected_complex_transition_deriv :
    ∀ (F : FloerCylinderInput) (s : ℝ) (a b : F.target.M) (y : F.target.E),
    y ∈ correctedOverlap F a b → ∀ v w : F.target.E,
      let f := correctedChartMap F a b
      let L := fderiv ℝ f y
      let H := fderiv ℝ (fderiv ℝ f) y
      L (fderiv ℝ (F.complexAt s a) y v w) + H v (F.complexAt s a y w) =
        fderiv ℝ (F.complexAt s b) (f y) (L v) (L w) + F.complexAt s b (f y) (H v w) := by
  intro F s a b y hy v w
  intro f L H
  obtain ⟨hopen, hsmooth, hmaps, htrans⟩ := corrected_complex_geometry.2 F a b
  have hf : ContDiffAt ℝ ∞ f y := hsmooth.contDiffAt (hopen.mem_nhds hy)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    norm_cast
  have hdf : HasFDerivAt f L y := (hf.differentiableAt h1le).hasFDerivAt
  have hL : HasFDerivAt (fderiv ℝ f) H y :=
    ((hf.fderiv_right (m := 1) h2le).differentiableAt le_rfl).hasFDerivAt
  have hJa : HasFDerivAt (F.complexAt s a) (fderiv ℝ (F.complexAt s a) y) y :=
    ((complexAt_contDiffAt F s a y hy.1).differentiableAt h1le).hasFDerivAt
  have hJb : HasFDerivAt (F.complexAt s b) (fderiv ℝ (F.complexAt s b) (f y)) (f y) :=
    ((complexAt_contDiffAt F s b (f y) (hmaps hy)).differentiableAt h1le).hasFDerivAt
  have hg := hL.clm_apply (hJa.clm_apply (hasFDerivAt_const w y))
  have hh := (hJb.comp y hdf).clm_apply (hL.clm_apply (hasFDerivAt_const w y))
  have heq : (fun z => fderiv ℝ f z (F.complexAt s a z w)) =ᶠ[𝓝 y]
      (fun z => F.complexAt s b (f z) (fderiv ℝ f z w)) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact htrans s z hz w
  have key := (hg.congr_of_eventuallyEq heq.symm).unique hh
  have hv := DFunLike.congr_fun key v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    Function.comp_apply, ContinuousLinearMap.comp_zero] at hv
  rw [add_comm (fderiv ℝ (F.complexAt s b) (f y) (L v) (L w))]
  exact hv

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
