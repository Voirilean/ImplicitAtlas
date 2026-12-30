import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior

/-!
# Local normal-crossing chart geometry for `NormalAt`

Provides:
* `eucCharts_of_normalAt` and `locallyCompactSpace_of_normalAt`;
* `exists_connected_smooth_nbhd`: arbitrarily small open neighbourhoods `V` of any point `y` such
  that `V ∩ S` is nonempty and connected;
* `dense_of_normalAt`: `S` is dense in `Y`;
* `zero_dim_univ`: when `m = 0`, `S = Set.univ` and every singleton is open.
-/

open Set Topology Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across

/-- Linear homeomorphism `(Fin a → ℂ) × (Fin b → ℝ) ≃ₜ EuclideanSpace ℝ (Fin m)` when `2 * a + b = m`,
mapping `0` to `0`. -/
def gwParamEquiv (a b m : ℕ) (h : 2 * a + b = m) :
    GWChartParameters a b ≃L[ℝ] EuclideanSpace ℝ (Fin m) := by
  have hfin : Module.finrank ℝ (GWChartParameters a b) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one, finrank_euclideanSpace_fin]
    omega
  exact (LinearEquiv.ofFinrankEq _ _ hfin).toContinuousLinearEquiv

theorem eucCharts_of_normalAt {Y : Type} [TopologicalSpace Y] {S : Set Y} {m : ℕ}
    (hN : ∀ y : Y, NormalAt S m y) : EucCharts m Y := by
  intro y
  obtain ⟨a, b, hab, U, hU, hy, e, he0, _, _⟩ := hN y
  let φ := gwParamEquiv a b m hab
  let ψ : C(EuclideanSpace ℝ (Fin m), Y) :=
    ⟨fun v => (e.symm (φ.symm v)).1,
      continuous_subtype_val.comp (e.symm.continuous.comp φ.symm.continuous)⟩
  refine ⟨ψ, ?_, ?_⟩
  · exact hU.isOpenEmbedding_subtypeVal.comp
      (e.symm.isOpenEmbedding.comp φ.symm.toHomeomorph.isOpenEmbedding)
  · change (e.symm (φ.symm 0)).1 = y
    rw [map_zero, ← he0, e.symm_apply_apply]

theorem locallyCompactSpace_of_normalAt {Y : Type} [TopologicalSpace Y] {S : Set Y} {m : ℕ}
    (hN : ∀ y : Y, NormalAt S m y) : LocallyCompactSpace Y := by
  have hE := eucCharts_of_normalAt hN
  refine ⟨fun x W hW => ?_⟩
  obtain ⟨U, hUW, hUopen, hxU⟩ := mem_nhds_iff.mp hW
  obtain ⟨ψ, hψ, h0⟩ := hE x
  have hpre : IsOpen (ψ ⁻¹' U) := hUopen.preimage ψ.continuous
  have h0pre : (0 : EuclideanSpace ℝ (Fin m)) ∈ ψ ⁻¹' U := by
    show ψ 0 ∈ U
    rw [h0]
    exact hxU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0pre
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin m)) (r / 2) ⊆ ψ ⁻¹' U := by
    intro v hv
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hv
    linarith
  refine ⟨ψ '' closedBall 0 (r / 2), ?_, ?_, (isCompact_closedBall 0 (r / 2)).image ψ.continuous⟩
  · have hmem : ψ '' ball (0 : EuclideanSpace ℝ (Fin m)) (r / 2) ∈ 𝓝 x := by
      have hopen : IsOpen (ψ '' ball (0 : EuclideanSpace ℝ (Fin m)) (r / 2)) :=
        hψ.isOpenMap _ isOpen_ball
      exact hopen.mem_nhds ⟨0, Metric.mem_ball_self (half_pos hr), h0⟩
    exact Filter.mem_of_superset hmem (Set.image_mono Metric.ball_subset_closedBall)
  · rintro _ ⟨v, hv, rfl⟩
    exact hUW (hcb_sub hv)

theorem isConnected_puncturedBall (r : ℝ) (hr : 0 < r) :
    IsConnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < r} := by
  let φ : ℝ × ℝ → ℂ := fun w => (Real.exp w.1 : ℂ) * Complex.exp (w.2 * Complex.I)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  let D : Set (ℝ × ℝ) := Set.Iio (Real.log r) ×ˢ Set.univ
  have hD_conn : IsConnected D := by
    refine ⟨⟨(Real.log r - 1, 0), ⟨by simp only [Set.mem_Iio]; linarith, trivial⟩⟩, ?_⟩
    exact (convex_Iio (Real.log r)).isPreconnected.prod isPreconnected_univ
  have himg : φ '' D = {z : ℂ | z ≠ 0 ∧ ‖z‖ < r} := by
    ext z
    constructor
    · rintro ⟨⟨u, θ⟩, ⟨hu, _⟩, rfl⟩
      have hnorm : ‖φ (u, θ)‖ = Real.exp u := by
        simp only [φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · intro h0
        have := congrArg norm h0
        rw [hnorm, norm_zero] at this
        exact (Real.exp_pos u).ne' this
      · rw [hnorm]
        exact (Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log hr)
    · rintro ⟨hz0, hzr⟩
      refine ⟨(Real.log ‖z‖, Complex.arg z), ⟨Real.log_lt_log (norm_pos_iff.mpr hz0) hzr, trivial⟩, ?_⟩
      simp only [φ]
      rw [Real.exp_log (norm_pos_iff.mpr hz0), Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I z
  rw [← himg]
  exact hD_conn.image φ hφ_cont.continuousOn

/-- Every open neighbourhood `W` of `y` contains an open neighbourhood `V ⊆ W` of `y` such that
`V ∩ S` is nonempty and connected. -/
theorem exists_connected_smooth_nbhd {Y : Type} [TopologicalSpace Y] {S : Set Y} {m : ℕ}
    (hN : ∀ y : Y, NormalAt S m y) (y : Y) {W : Set Y} (hW : IsOpen W) (hyW : y ∈ W) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ S) := by
  obtain ⟨a, b, _, U, hU, hyU, e, he0, hS, _⟩ := hN y
  have hpre_open : IsOpen (e.symm ⁻¹' {t : ↥U | t.1 ∈ W}) :=
    (hW.preimage continuous_subtype_val).preimage e.symm.continuous
  have h0_mem : (0 : GWChartParameters a b) ∈ e.symm ⁻¹' {t : ↥U | t.1 ∈ W} := by
    show (e.symm 0).1 ∈ W
    rw [← he0, e.symm_apply_apply]
    exact hyW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  let B : Set (GWChartParameters a b) := Metric.ball 0 r
  let V : Set Y := Subtype.val '' (e.symm '' B)
  have hV_open : IsOpen V :=
    hU.isOpenMap_subtype_val _ (e.symm.isOpenMap _ isOpen_ball)
  have hyV : y ∈ V := by
    refine ⟨⟨y, hyU⟩, ⟨0, Metric.mem_ball_self hr, ?_⟩, rfl⟩
    rw [← he0, e.symm_apply_apply]
  have hVW : V ⊆ W := by
    rintro _ ⟨t, ⟨q, hq, rfl⟩, rfl⟩
    exact hball hq
  let B_smooth : Set (GWChartParameters a b) :=
    (Set.univ.pi fun _ : Fin a => {z : ℂ | z ≠ 0 ∧ ‖z‖ < r}) ×ˢ
    (Set.univ.pi fun _ : Fin b => Metric.ball (0 : ℝ) r)
  have hB_smooth_conn : IsConnected B_smooth := by
    refine IsConnected.prod ?_ ?_
    · exact isConnected_univ_pi.mpr fun _ => isConnected_puncturedBall r hr
    · exact isConnected_univ_pi.mpr fun _ =>
        ⟨⟨0, Metric.mem_ball_self hr⟩, (convex_ball (0 : ℝ) r).isPreconnected⟩
  have hVS : V ∩ S = (fun q => (e.symm q).1) '' B_smooth := by
    ext x
    constructor
    · rintro ⟨⟨t, ⟨q, hq, rfl⟩, rfl⟩, hxS⟩
      refine ⟨q, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hq
      have hq1 : ∀ i, ‖q.1 i‖ < r := (pi_norm_lt_iff hr).mp hq.1
      have hq2 : ∀ j, ‖q.2 j‖ < r := (pi_norm_lt_iff hr).mp hq.2
      have hne : ∀ i, q.1 i ≠ 0 := by
        have := (hS (e.symm q)).mp hxS
        rwa [e.apply_symm_apply] at this
      refine ⟨fun i _ => ⟨hne i, hq1 i⟩, fun j _ => ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hq2 j
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_ball : q ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
        refine ⟨(pi_norm_lt_iff hr).mpr fun i => (hq1 i trivial).2,
          (pi_norm_lt_iff hr).mpr fun j => ?_⟩
        have hj := hq2 j trivial
        rwa [Metric.mem_ball, dist_zero_right] at hj
      refine ⟨⟨e.symm q, ⟨q, hq_ball, rfl⟩, rfl⟩, ?_⟩
      rw [hS (e.symm q), e.apply_symm_apply]
      exact fun i => (hq1 i trivial).1
  refine ⟨V, hV_open, hyV, hVW, ?_⟩
  rw [hVS]
  exact hB_smooth_conn.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn

theorem dense_of_normalAt {Y : Type} [TopologicalSpace Y] {S : Set Y} {m : ℕ}
    (hN : ∀ y : Y, NormalAt S m y) : Dense S := by
  rw [dense_iff_inter_open]
  intro W hW ⟨y, hyW⟩
  obtain ⟨V, _, _, hVW, hconn⟩ := exists_connected_smooth_nbhd hN y hW hyW
  obtain ⟨x, hxV, hxS⟩ := hconn.nonempty
  exact ⟨x, hVW hxV, hxS⟩

theorem zero_dim_univ {Y : Type} [TopologicalSpace Y] {S : Set Y}
    (hN : ∀ y : Y, NormalAt S 0 y) : S = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨a, b, hab, U, _, hyU, e, _, hS, _⟩ := hN y
  have ha : a = 0 := by omega
  subst ha
  rw [hS ⟨y, hyU⟩]
  intro i
  exact Fin.elim0 i

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
