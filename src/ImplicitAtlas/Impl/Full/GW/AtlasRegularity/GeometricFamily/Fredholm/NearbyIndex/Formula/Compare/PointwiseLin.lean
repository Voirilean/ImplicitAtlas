import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FormExt
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbCompat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.LinearizePerturb
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.ZeroOrderCompat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic

/-!
# Operator comparison (`OperatorCompare`) under `SmoothFrame B`

Assembles:
- `FormExt` (`form_ext`),
- `Cocycle` (`localFld_contDiffOn_and_ae_eq`, `ae_eq_applySmooth_of_contDiffOn`, `mem_sobolevSections_of_smooth`),
- `LinearizeDbar` + `LinearizePerturb` (pointwise linearization formula at regular points),
- `ZeroOrderCompat` + `CompactZeroOrder` (compact zero-order multiplier `M_Z`),
- `Residual.Diff.Points.Basic.proved` (`UniformMovingPoints`),
to prove `OperatorCompare` parameterized by `SmoothFrame B` (Rule A + Rule B).
All accesses to `B : BundleData` use named field projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Basic

set_option maxHeartbeats 1600000

/-- Pointwise linearization formula at a regular point `y ∈ B.bundle.S.core a` for any
`x = (ξ, e) : L × g.D.S.E`, expressed in frame `B.e`. -/
lemma pointwise_linearization {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (heq : w.EquationAt p)
    {r_dom : ℝ} (hr_dom : 0 < r_dom) (hdom : ∀ ξ' : (w.f p).X, ‖ξ'‖ ≤ r_dom → ξ' ∈ w.dom p)
    {R : ℝ} (hR : 0 < R) (idx : Fin I.r → Fin g.c.m)
    {ζ : Fin I.r → (w.f p).X → PlaneCoord}
    (hζ_c2 : ∀ j, ContDiffOn ℝ 2 (ζ j) (Metric.ball 0 (2 * R)))
    (hζ_pts : ∀ j, ∀ ξ' ∈ Metric.ball (0 : (w.f p).X) (2 * R),
      ζ j ξ' ∈ disk 1 ∧ w.pts p ξ' j = g.c.pos p (idx j) (ζ j ξ'))
    (B : BundleData I g p) (hS : SmoothFrame B)
    (a : B.A) {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target)
    (hreg : (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg)
    (ηx : (w.f p).X) (hdiff : DifferentiableAt ℝ (localFld w B ηx a) y) :
    let t₀ : Mark I.r := fun j => ζ j 0
    formVal w B ((w.f p).D ηx) a y =
      (B.bundle.localOperator a).applySmooth (localFld w B ηx a) y +
      (Z_total B idx t₀ a y).mulVec (localFld w B ηx a y) +
      (∑ k : Fin (Module.finrank ℝ g.D.S.E), ((perturbBasis g).repr (w.coeff p ηx) k) • β_E B idx t₀ k a y) +
      (∑ j : Fin I.r, ∑ c : Fin 2, (fderiv ℝ (ζ j) 0 ηx c) • β_pt B idx t₀ j c a y) := by
  intro t₀
  have ht₀_disk2 : ∀ j, t₀ j ∈ disk 2 := fun j => by
    have h1 := (hζ_pts j 0 (Metric.mem_ball_self (by linarith))).1
    rw [disk, Metric.mem_ball, dist_zero_right] at h1 ⊢; linarith
  have hζ_d : ∀ j, DifferentiableAt ℝ (ζ j) 0 := fun j =>
    ((hζ_c2 j).differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
  -- EquationAt derivative of `s ↦ formVal w B ((w.f p).F (s • ηx)) a y` at `s = 0`.
  have hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg := by
    unfold chartMap
    rwa [← congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))]
  have hEq_d : HasDerivAt (fun s : ℝ => formVal w B ((w.f p).F (s • ηx)) a y)
      (formVal w B ((w.f p).D ηx) a y) 0 := by
    let E : I.V →L[ℝ] I.R := (B.e a ((B.bundle.S.chart a).symm y)).symm.toContinuousLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt 0
      (heq.2.2.2 ηx (chartMap B a y) hreg_r (chartDir B a y))
  -- For small `s`, `s • ηx ∈ w.dom p` and `s • ηx ∈ ball 0 (2 * R)`.
  have hsmall_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      s • ηx ∈ w.dom p ∧ s • ηx ∈ Metric.ball (0 : (w.f p).X) (2 * R) := by
    have hcont : ContinuousAt (fun s : ℝ => s • ηx) 0 := continuousAt_id.smul continuousAt_const
    have hpos_min : 0 < min r_dom (2 * R) := lt_min hr_dom (by linarith)
    have h1 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s • ηx ∈ Metric.ball (0 : (w.f p).X) (min r_dom (2 * R)) :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_self] using hpos_min))
    filter_upwards [h1] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    refine ⟨hdom (s • ηx) (le_of_lt (lt_of_lt_of_le hs (min_le_left _ _))), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le hs (min_le_right _ _)
  -- On small `s`, `formVal w B ((w.f p).F (s • ηx)) a y = dbarCoord + pertCoordChart`.
  have hsum_ev : (fun s : ℝ => formVal w B ((w.f p).F (s • ηx)) a y) =ᶠ[𝓝 (0 : ℝ)]
      fun s =>
        dbarCoord B a y (s • localFld w B ηx a y) (s • fderiv ℝ (localFld w B ηx a) y) +
        pertCoordChart B idx a y (s • w.coeff p ηx) (fun j => ζ j (s • ηx)) (s • localFld w B ηx a y) := by
    filter_upwards [hsmall_ev] with s ⟨hs_dom, hs_ball⟩
    obtain ⟨hx_reg, _, hform⟩ := heq.1 (s • ηx) hs_dom
    have ht2 : ∀ j, ζ j (s • ηx) ∈ disk 2 := fun j => by
      have h1 := (hζ_pts j (s • ηx) hs_ball).1
      rw [disk, Metric.mem_ball, dist_zero_right] at h1 ⊢; linarith
    have hpts : ∀ j, w.pts p (s • ηx) j = g.c.pos p (idx j) (ζ j (s • ηx)) :=
      fun j => (hζ_pts j (s • ηx) hs_ball).2
    have h1 := dbarCoord_eq_antilinearPart hg B hS a hs_dom hy hdiff
    have h2 := pertCoordChart_eq_pullback hg hp B idx a hy hreg ht2 hpts hx_reg
    have hres := hform (chartMap B a y) hreg_r (chartDir B a y)
    have hq_eq : (g.D.norm p).ν (chartMap B a y) = point g p ((B.bundle.S.chart a).symm y) :=
      (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y)).symm
    have hpar : (w.tuple p (s • ηx)).param = g.D.S.center.param + s • w.coeff p ηx := by
      simp [W.tuple]
    have hcongr_q : ∀ (q₁ q₂ : g.D.C p), q₁ = q₂ →
        (B.e a ((B.bundle.S.chart a).symm y)).symm
          (g.tube.pt ((w.tuple p (s • ηx)).map q₁) (g.u p q₁)
            (gwResidual ((g.D.norm p).surface.j (chartMap B a y))
              (I.J.ac.endo ((w.tuple p (s • ηx)).map q₁))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (s • ηx)).map ((g.D.norm p).ν l)) (chartMap B a y))
              (fun a_1 => g.D.S.lam.pullback (w.tuple p (s • ηx)).param (g.D.base p)
                (fun i => (w.pts p (s • ηx) i).val) (fun i => ⟨hx_reg i, (w.pts p (s • ηx) i).property⟩)
                (chartMap B a y) ((w.tuple p (s • ηx)).map q₁) a_1)
              (chartDir B a y))) =
        (B.e a ((B.bundle.S.chart a).symm y)).symm
          (g.tube.pt ((w.tuple p (s • ηx)).map q₂) (g.u p q₂)
            (gwResidual ((g.D.norm p).surface.j (chartMap B a y))
              (I.J.ac.endo ((w.tuple p (s • ηx)).map q₂))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p (s • ηx)).map ((g.D.norm p).ν l)) (chartMap B a y))
              (fun a_1 => g.D.S.lam.pullback (w.tuple p (s • ηx)).param (g.D.base p)
                (fun i => (w.pts p (s • ηx) i).val) (fun i => ⟨hx_reg i, (w.pts p (s • ηx) i).property⟩)
                (chartMap B a y) ((w.tuple p (s • ηx)).map q₂) a_1)
              (chartDir B a y))) := by
      rintro q₁ _ rfl; rfl
    unfold formVal
    rw [hres, hcongr_q _ _ hq_eq, h1, h2]
    simp only [gwResidual, map_add, hpar]; rfl
  have hd_dbar := hasDerivAt_dbarCoord hg B hS a hy (localFld w B ηx a y) (fderiv ℝ (localFld w B ηx a) y)
  have hd_pert := hasDerivAt_pertCoordChart hg hp B hS idx a hy hζ_d ht₀_disk2 ηx (w.coeff p ηx)
    (localFld w B ηx a y)
  have hder_eq := (hEq_d.congr_of_eventuallyEq hsum_ev.symm).unique (hd_dbar.add hd_pert)
  rw [hder_eq]
  have hop : (1 / 2 : ℝ) • (fderiv ℝ (localFld w B ηx a) y (planeDir 0) +
      (B.bundle.J.J a y).mulVec (fderiv ℝ (localFld w B ηx a) y (planeDir 1))) +
      (Z_dbar_raw B a y).mulVec (localFld w B ηx a y) =
      (B.bundle.localOperator a).applySmooth (localFld w B ηx a) y +
        (Z_dbar B a y).mulVec (localFld w B ηx a y) := by
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, CompactNormalizedBundle.localOperator,
      ChartFirstOrder.fromConnection, Z_dbar, Matrix.sub_mulVec, Fin.sum_univ_two, Fin.isValue]
    simp only [if_pos, Fin.one_eq_zero_iff, if_neg, Nat.succ_ne_self, not_false_eq_true,
      ite_true, ite_false, one_ne_zero, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
    module
  rw [← add_assoc, ← add_assoc, hop, Z_total, Matrix.add_mulVec]
  abel

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Basic
end
