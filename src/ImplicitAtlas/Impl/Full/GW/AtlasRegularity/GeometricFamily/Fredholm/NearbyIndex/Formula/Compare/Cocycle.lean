import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.SobolevHelpers
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
# Cocycle transformation for `(0,1)`-forms, Sobolev helpers, and `localFld` regularity

Proves:
1. `antilinear_cocycle_F`: any `(j, J)`-antilinear form `ω : ℂ →ₗ[ℝ] I.V` evaluated on `chartDir`
   transforms by the cocycle `B.bundle.F.trans`.
2. `localFld_eq_and_diff`: on every chart core, `localFld w B (inc.i (ξ, e)) a` agrees a.e. with
   `RW.sec ξ.val a` and is `C¹` on `B.bundle.S.core a`.
3. `mem_sobolevSections_of_smooth`, `ae_eq_applySmooth`, and `isCompactOperator_sum_smulRight`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

private lemma planeCoord_decomp (v : PlaneCoord) :
    v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir]

/-- Any `(j, J)`-antilinear form `ω : ℂ →ₗ[ℝ] I.V` at `chartMap B a y` transforms under
chart changes by the `(0,1)`-bundle cocycle `B.bundle.F.trans`. -/
theorem antilinear_cocycle_F {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (a b : B.A) {y : PlaneCoord} (hy : y ∈ B.bundle.S.overlap a b)
    (om : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, om (Complex.I * v) = -(I.J.ac.endo (baseMap B a y) (om v))) :
    (B.e b ((B.bundle.S.chart a).symm y)).symm (om (chartDir B b (B.bundle.S.change a b y))) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)).mulVec
        ((B.e a ((B.bundle.S.chart a).symm y)).symm (om (chartDir B a y))) := by
  set z := (B.bundle.S.chart a).symm y
  set y' := B.bundle.S.change a b y
  have hy_a : y ∈ (B.bundle.S.chart a).target := hy.1
  have hz_a : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hy_a
  have hz_b : z ∈ (B.bundle.S.chart b).source := hy.2
  have hy'_b : y' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hz_b
  have hsymm_y' : (B.bundle.S.chart b).symm y' = z := (B.bundle.S.chart b).left_inv hz_b
  -- Chain rule: `chartMap B a = chartMap B b ∘ change a b` near `y`.
  have hcomp_ev : chartMap B a =ᶠ[𝓝 y] chartMap B b ∘ B.bundle.S.change a b := by
    filter_upwards [(B.bundle.hasOpenOverlaps a b).mem_nhds hy] with u hu
    dsimp only [Function.comp_apply, chartMap, ChartSystem.change]
    congr 1
    exact ((B.bundle.S.chart b).left_inv hu.2).symm
  have hf_b : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B b) y' :=
    ((chartMap_contMDiffOn B b).contMDiffAt ((B.bundle.S.isOpen_target b).mem_nhds hy'_b)).mdifferentiableAt
      (by simp)
  have hch_d : DifferentiableAt ℝ (B.bundle.S.change a b) y :=
    ((B.bundle.smoothAtlas 1 a b).differentiableOn (by norm_num)).differentiableAt
      ((B.bundle.hasOpenOverlaps a b).mem_nhds hy)
  have hdir_a : chartDir B a y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B b) y'
        (fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)) := by
    unfold chartDir
    rw [hcomp_ev.mfderiv_eq, mfderiv_comp y hf_b hch_d.mdifferentiableAt]
    simp [mfderiv_eq_fderiv]; rfl
  set α : ℝ := (fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)) 0
  set β : ℝ := (fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)) 1
  have hdir_split : chartDir B a y =
      α • chartDir B b y' + β • (Complex.I * chartDir B b y') := by
    rw [hdir_a, planeCoord_decomp (fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)),
      map_add, _root_.map_smul, _root_.map_smul, chartMap_mfderiv_j B b hy'_b]
    rfl
  set va := (B.e a z).symm (om (chartDir B a y))
  set vb := (B.e b z).symm (om (chartDir B b y'))
  set Jb := B.bundle.J.J b y'
  have hJb_e : ∀ w, (B.e b z).symm (I.J.ac.endo (baseMap B a y) (B.e b z w)) = Jb.mulVec w := by
    intro w
    have h1 := B.e_J b z hz_b w
    have h2 : B.bundle.S.chart b z = y' := rfl
    rw [h2] at h1
    change (B.e b z).symm (I.J.ac.endo (fibMap g p ((fibCurve g p).ν z)) (B.e b z w)) = Jb.mulVec w
    rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
  have hωa : (B.e b z).symm (om (chartDir B a y)) =
      (α • (1 : Matrix _ _ ℝ) - β • Jb).mulVec vb := by
    rw [hdir_split, map_add, _root_.map_smul, _root_.map_smul, hanti, map_add, _root_.map_smul, _root_.map_smul, map_neg]
    have h2 : (B.e b z).symm (I.J.ac.endo (baseMap B a y) (om (chartDir B b y'))) = Jb.mulVec vb := by
      have := hJb_e vb
      simpa [vb] using this
    rw [h2, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, sub_eq_add_neg, smul_neg]
  have htrans_a : (B.e b z).symm (om (chartDir B a y)) =
      (B.bundle.T.trans a b z).mulVec va := by
    have h1 := B.e_trans a b z hz_a hz_b va
    have := congrArg (B.e b z).symm h1
    simpa [va] using this.symm
  have hzo := B.bundle.zeroOne a b y hy
  have hmul_eq : (α • (1 : Matrix _ _ ℝ) - β • Jb).mulVec vb =
      (α • (1 : Matrix _ _ ℝ) - β • Jb).mulVec ((B.bundle.F.trans a b z).mulVec va) := by
    rw [← hωa, htrans_a, Matrix.mulVec_mulVec]
    exact congrArg (fun M => M.mulVec va) hzo.symm
  -- `(α, β) ≠ (0, 0)` since `change a b` has smooth inverse `change b a`.
  have hαβ : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hv0 : fderiv ℝ (B.bundle.S.change a b) y (planeDir 0) = 0 := by
      rw [planeCoord_decomp (fderiv ℝ (B.bundle.S.change a b) y (planeDir 0))]
      change α • planeDir 0 + β • planeDir 1 = 0
      rw [hα0, hβ0]; simp
    have hdir0 : chartDir B a y = 0 := by rw [hdir_a, hv0, map_zero]
    exact chartDir_ne_zero B a hy_a hdir0
  have hsq : Jb * Jb = -1 := B.bundle.J.sq b y' hy'_b
  have hinv : ((α ^ 2 + β ^ 2)⁻¹ • (α • (1 : Matrix _ _ ℝ) + β • Jb)) *
      (α • (1 : Matrix _ _ ℝ) - β • Jb) = 1 := by
    have hprod : (α • (1 : Matrix _ _ ℝ) + β • Jb) * (α • (1 : Matrix _ _ ℝ) - β • Jb) =
        (α ^ 2 + β ^ 2) • (1 : Matrix _ _ ℝ) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hsq, smul_neg, smul_smul, sub_neg_eq_add, add_smul, sq]
      module
    rw [Matrix.smul_mul, hprod, smul_smul, inv_mul_cancel₀ hαβ, one_smul]
  have hres := congrArg ((α ^ 2 + β ^ 2)⁻¹ • (α • (1 : Matrix _ _ ℝ) + β • Jb)).mulVec hmul_eq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.one_mulVec] at hres
  exact hres

/-- On each chart core, `localFld w B (inc.i (ξ, e)) a` is `C¹` and agrees a.e. with `RW.sec ξ.val a`. -/
theorem localFld_contDiffOn_and_ae_eq {I : Context} {g : G I} {w : W g} {p : g.D.P}
    (B : BundleData I g p) (hk : 6 ≤ g.D.k)
    {Wsp Ysp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
    [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] I.R)
    (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] I.R)
    (inc : CanonicalInclusions I g w p B RW RY evP evM evQ)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (e : g.D.S.E) (a : B.A) :
    ContDiffOn ℝ 1 (localFld w B (inc.i (ξ, e)) a) (B.bundle.S.core a) ∧
      RW.sec ξ.val a =ᵐ[volume.restrict (B.bundle.S.core a)] localFld w B (inc.i (ξ, e)) a := by
  have hcond : ChartSobolevPointwiseCondition g.D.k 1 2 := by
    have h6 : (6 : ℝ) ≤ (g.D.k : ℝ) := by exact_mod_cast hk
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    unfold ChartSobolevPointwiseCondition
    rw [h2, Nat.cast_one]
    linarith
  have hU : IsOpen (B.bundle.S.core a) := B.bundle.S.isOpen_core a
  have hsub : B.bundle.S.core a ⊆ (B.bundle.S.chart a).target :=
    subset_closure.trans (B.bundle.S.relCompact_core a).2
  have hrep : ∀ i, HasChartCkRepresentative (B.bundle.S.core a) 1 (fun x => RW.sec ξ.val a x i) :=
    fun i =>
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
        (B.bundle.S.core a) hU g.D.k 1 2 ⟨by norm_num, by norm_num⟩ hcond _ ((RW.mem ξ.val).2 a i)
  choose F hF hFe using hrep
  let G : PlaneCoord → I.R := fun x i => F i x
  have hG : ContDiffOn ℝ (1 : ℕ) G (B.bundle.S.core a) := contDiffOn_pi.2 hF
  have hGae : RW.sec ξ.val a =ᵐ[volume.restrict (B.bundle.S.core a)] G := by
    filter_upwards [ae_all_iff.2 hFe] with x hx; exact funext hx
  have hEqOn : EqOn (localFld w B (inc.i (ξ, e)) a) G (B.bundle.S.core a) := by
    intro y hy
    set z := (B.bundle.S.chart a).symm y
    have hz : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target (hsub hy)
    have hcz : B.bundle.S.chart a z = y := (B.bundle.S.chart a).right_inv (hsub hy)
    have hpv1 : IsPointValue B.bundle.S (RW.sec ξ.val) a z (localFld w B (inc.i (ξ, e)) a y) :=
      inc.i_fld ξ e a z hz
    rcases hpv1 with ⟨_, F₁, V₁, hV₁_open, hcz_V₁, _, hF₁_cont, hF₁_ae, hF₁_val⟩
    rw [hcz] at hcz_V₁ hF₁_val
    have hae_int : F₁ =ᵐ[volume.restrict (V₁ ∩ B.bundle.S.core a)] G :=
      Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left hF₁_ae.symm)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right hGae)
    have heq_int : EqOn F₁ G (V₁ ∩ B.bundle.S.core a) :=
      Measure.eqOn_open_of_ae_eq (μ := volume) hae_int (hV₁_open.inter hU)
        (hF₁_cont.mono inter_subset_left) (hG.continuousOn.mono inter_subset_right)
    exact hF₁_val.symm.trans (heq_int ⟨hcz_V₁, hy⟩)
  refine ⟨hG.congr hEqOn, hGae.trans (ae_restrict_of_forall_mem hU.measurableSet fun y hy => (hEqOn hy).symm)⟩


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
