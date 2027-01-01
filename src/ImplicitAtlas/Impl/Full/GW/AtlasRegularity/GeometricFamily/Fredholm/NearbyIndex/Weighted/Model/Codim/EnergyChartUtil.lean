import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Field
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Pullback.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Local Chart Pullback and Inverse Utilities

Provides the local smooth inverse of `endToDisc` and local `W^{k,2}` pullback + matrix-multiplier
transfer lemmas used by `EnergyChart.lean`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (isChartSobolevVec_restrict)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up (isChartSobolev_of_contDiffOn)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def endExpArgInv : ℂ →L[ℝ] PlaneCoord :=
  (LinearEquiv.ofBijective endExpArg.toLinearMap endExpArg_bijective).symm.toLinearMap.toContinuousLinearMap

lemma endExpArg_inv_apply (y : PlaneCoord) : endExpArgInv (endExpArg y) = y :=
  (LinearEquiv.ofBijective endExpArg.toLinearMap endExpArg_bijective).symm_apply_apply y

lemma endExpArg_apply_inv (z : ℂ) : endExpArg (endExpArgInv z) = z :=
  (LinearEquiv.ofBijective endExpArg.toLinearMap endExpArg_bijective).apply_symm_apply z

lemma endToDisc_local_inverse (y₀ : PlaneCoord) :
    ∃ (U V : Set PlaneCoord) (Ψ : PlaneCoord → PlaneCoord),
      IsOpen U ∧ y₀ ∈ U ∧ IsOpen V ∧ endToDisc y₀ ∈ V ∧
      MapsTo endToDisc U V ∧ MapsTo Ψ V U ∧
      LeftInvOn Ψ endToDisc U ∧ LeftInvOn endToDisc Ψ V ∧
      (∀ r : ℕ, ContDiffOn ℝ r Ψ V) ∧
      HasSmoothChartInverse U endToDisc ∧ HasSmoothChartInverse V Ψ := by
  let rot : ℂ := Complex.exp (-endExpArg y₀)
  let Ψ : PlaneCoord → PlaneCoord := fun z => y₀ + endExpArgInv (Complex.log (rot * planeToC z))
  let S : Set PlaneCoord := {z | rot * planeToC z ∈ Complex.slitPlane}
  have hS_open : IsOpen S :=
    Complex.isOpen_slitPlane.preimage (continuous_const.mul planeToC.continuous)
  have hΨ_smooth : ContDiffOn ℝ ∞ Ψ S := fun z hz => by
    have hlog : ContDiffAt ℝ ∞ Complex.log (rot * planeToC z) :=
      (Complex.contDiffAt_log hz).restrict_scalars ℝ
    have hmul : ContDiffAt ℝ ∞ (fun w : PlaneCoord => rot * planeToC w) z :=
      contDiffAt_const.mul planeToC.contDiff.contDiffAt
    exact (contDiffAt_const.add
      (endExpArgInv.contDiff.contDiffAt.comp _ (hlog.comp z hmul))).contDiffWithinAt
  have hright : ∀ z ∈ S, endToDisc (Ψ z) = z := fun z hz => by
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp]
    simp only [Ψ, map_add, endExpArg_apply_inv, Complex.exp_add]
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hz), ← mul_assoc, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul]
  let U : Set PlaneCoord := {y | |y 0 - y₀ 0| < 1 / 4}
  have hU_open : IsOpen U :=
    isOpen_lt (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub
      continuous_const).abs) continuous_const
  have hy₀U : y₀ ∈ U := by simp [U]
  have hU_S : MapsTo endToDisc U S := fun y hy => by
    change rot * planeToC (endToDisc y) ∈ Complex.slitPlane
    rw [planeToC_endToDisc_eq_exp, show rot = Complex.exp (-endExpArg y₀) from rfl, ← Complex.exp_add]
    have harg : -endExpArg y₀ + endExpArg y = endExpArg (y - y₀) := by rw [map_sub]; ring
    rw [harg]; left; rw [Complex.exp_re, endExpArg_im, Real.cos_neg]
    have hlt : |2 * Real.pi * (y - y₀) 0| < Real.pi / 2 := by
      have h0 : (y - y₀) 0 = y 0 - y₀ 0 := rfl
      rw [h0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hy' : |y 0 - y₀ 0| < 1 / 4 := hy
      nlinarith [Real.pi_pos]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
  have hleft : LeftInvOn Ψ endToDisc U := fun y hy => by
    simp only [Ψ, planeToC_endToDisc_eq_exp]
    have harg : -endExpArg y₀ + endExpArg y = endExpArg (y - y₀) := by rw [map_sub]; ring
    have hy' := abs_lt.mp (show |y 0 - y₀ 0| < 1 / 4 from hy)
    rw [show rot = Complex.exp (-endExpArg y₀) from rfl, ← Complex.exp_add, harg, Complex.log_exp]
    · rw [endExpArg_inv_apply, add_sub_cancel]
    · rw [endExpArg_im]; change -Real.pi < -(2 * Real.pi * (y 0 - y₀ 0)); nlinarith [Real.pi_pos]
    · rw [endExpArg_im]; change -(2 * Real.pi * (y 0 - y₀ 0)) ≤ Real.pi; nlinarith [Real.pi_pos]
  let V : Set PlaneCoord := S ∩ Ψ ⁻¹' U
  have hV_open : IsOpen V := hΨ_smooth.continuousOn.isOpen_inter_preimage hS_open hU_open
  have hmaps_UV : MapsTo endToDisc U V := fun y hy => ⟨hU_S hy, by show Ψ (endToDisc y) ∈ U; rw [hleft hy]; exact hy⟩
  have hmaps_VU : MapsTo Ψ V U := fun z hz => hz.2
  have hright_V : LeftInvOn endToDisc Ψ V := fun z hz => hright z hz.1
  have him_U : endToDisc '' U = V :=
    Subset.antisymm hmaps_UV.image_subset fun z hz => ⟨Ψ z, hz.2, hright z hz.1⟩
  have him_V : Ψ '' V = U :=
    Subset.antisymm hmaps_VU.image_subset fun y hy => ⟨endToDisc y, hmaps_UV hy, hleft hy⟩
  refine ⟨U, V, Ψ, hU_open, hy₀U, hV_open, hmaps_UV hy₀U, hmaps_UV, hmaps_VU, hleft, hright_V,
    fun r => (hΨ_smooth.mono inter_subset_left).of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · rw [HasSmoothChartInverse, him_U]
    exact ⟨hV_open, Ψ, fun r => (hΨ_smooth.mono inter_subset_left).of_le (by exact_mod_cast le_top), hleft⟩
  · rw [HasSmoothChartInverse, him_V]
    exact ⟨hU_open, endToDisc, fun r => endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top), hright_V⟩

lemma isChartSobolevVec_const_ball {ι : Type} [Fintype ι] (k : ℕ) (x₀ : PlaneCoord) (r : ℝ)
    (c : ι → ℝ) :
    IsChartSobolevVec (ball x₀ r) k 2 (fun _ => c) := fun _ =>
  isChartSobolev_of_contDiffOn isOpen_ball isOpen_univ
    ((isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (subset_univ _) contDiffOn_const

lemma isChartSobolevVec_congr_ae {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f g : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f)
    (hae : f =ᵐ[volume.restrict U] g) :
    IsChartSobolevVec U k 2 g := fun i =>
  (chartCalculus.1 U hU k 2 ⟨by norm_num, by norm_num⟩ _ _
    (hae.mono fun y hy => congrFun hy i) (hf i)).1

lemma continuousOn_mulVec_comp {ι : Type} [Fintype ι] {U V : Set PlaneCoord}
    {Φ : PlaneCoord → PlaneCoord} {M : PlaneCoord → Matrix ι ι ℝ} {g : PlaneCoord → ι → ℝ}
    (hΦ : ContinuousOn Φ U) (hmaps : MapsTo Φ U V)
    (hM : ContinuousOn (fun z i j => M z i j) U) (hg : ContinuousOn g V) :
    ContinuousOn (fun z => (M z).mulVec (g (Φ z))) U := by
  have hcomp : ContinuousOn (fun z => g (Φ z)) U := hg.comp hΦ hmaps
  apply continuousOn_pi.mpr; intro i
  change ContinuousOn (fun z => ∑ j, M z i j * g (Φ z) j) U
  exact continuousOn_finset_sum _ fun j _ =>
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) j).mul (continuousOn_pi.mp hcomp j)

lemma local_pullback_mul {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {z₀ : PlaneCoord}
    (hU : IsOpen U) (hV : IsOpen V) (hz₀ : z₀ ∈ U)
    {Φ : PlaneCoord → PlaneCoord} (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U)
    (hmaps : MapsTo Φ U V) (hinv : HasSmoothChartInverse U Φ)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ r : ℕ, ContDiffOn ℝ r (fun z i j => M z i j) U)
    {k : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hg_c : ContinuousOn g V) (hg_s : IsChartSobolevVec V k 2 g)
    (heq : EqOn f (fun z => (M z).mulVec (g (Φ z))) U) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContinuousOn f W ∧ IsChartSobolevVec W k 2 f := by
  obtain ⟨r, hr, hcb⟩ := (Metric.nhds_basis_closedBall (x := z₀)).mem_iff.mp (hU.mem_nhds hz₀)
  have hWsub : ball z₀ r ⊆ U := ball_subset_closedBall.trans hcb
  have hrc : IsChartRelCompact (ball z₀ r) U :=
    ⟨(isCompact_closedBall z₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans hcb⟩
  have h2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, V', hV', hV'V, _, hpb⟩ :=
    pullback ι U V hU hV Φ hΦ hmaps hinv k 2 h2 (ball z₀ r) isOpen_ball hrc
  have hcomp_s : IsChartSobolevVec (ball z₀ r) k 2 (fun z => g (Φ z)) :=
    (hpb g (isChartSobolevVec_restrict V V' hV' (subset_closure.trans hV'V.2) k 2 hg_s)).1
  obtain ⟨_, _, hmul⟩ := matrixMultiplier ι U hU M hM k 2 h2 (ball z₀ r) isOpen_ball hrc
  refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, hWsub, ?_, ?_⟩
  · exact ((continuousOn_mulVec_comp (hΦ 0).continuousOn hmaps (hM 0).continuousOn hg_c).mono hWsub).congr
      fun z hz => heq (hWsub hz)
  · exact isChartSobolevVec_congr_ae isOpen_ball (hmul _ hcomp_s).1
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz => (heq (hWsub hz)).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
