import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Center
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev

/-! From a smooth parameter germ vanishing on the central disk to the
actual weak Sobolev norm, with one constant for all small parameters. -/
noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open AN EL Set Filter Topology MeasureTheory
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 1200000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type} [Fintype ι]

def wordJet (f : PlaneCoord → ι → ℝ) (w : List (Fin 2)) (z : PlaneCoord) (i : ι) : ℝ :=
  dirDerivWord w (fun u => f u i) z

theorem wordJet_weak {f : PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f z i) (disk 2)) (k : ℕ) :
    HasCovJet (disk 2) 0 k f (wordJet f) := by
  intro w hk
  clear hk
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons d w ih =>
    refine ⟨_, ih, (chartWeakCovDeriv_zero_iff _ _ _).mpr ?_⟩
    intro i
    exact chartWeakDeriv_of_contDiffOn Metric.isOpen_ball
      ((contDiffOn_dirDerivWord Metric.isOpen_ball (hf i) w).of_le (by simp)) d

theorem smooth_word {U : Set P} (hU : IsOpen U) {f : P → PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun a : P × PlaneCoord => f a.1 a.2) (U ×ˢ disk 2))
    (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun a : P × PlaneCoord => dirDerivWord w (f a.1) a.2) (U ×ˢ disk 2) := by
  have ho : IsOpen (U ×ˢ disk 2) := hU.prod Metric.isOpen_ball
  induction w with
  | nil => exact hf
  | cons d w ih =>
    let H := fun a : P × PlaneCoord => dirDerivWord w (f a.1) a.2
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ H) (U ×ˢ disk 2) :=
      (ih.fderivWithin ho.uniqueDiffOn (m := ∞) (by simp)).congr fun x hx =>
        (fderivWithin_of_isOpen ho hx).symm
    refine (hd.clm_apply (contDiffOn_const (c := ((0:P), planeDir d)))).congr ?_
    rintro ⟨p,z⟩ hz
    have hH : DifferentiableAt ℝ H (p,z) :=
      (ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he : HasFDerivAt (fun u : PlaneCoord => (p,u))
        ((0 : PlaneCoord →L[ℝ] P).prod (ContinuousLinearMap.id ℝ PlaneCoord)) z :=
      (hasFDerivAt_const p z (𝕜 := ℝ)).prod (hasFDerivAt_id _)
    change fderiv ℝ (H ∘ fun u => (p,u)) z (planeDir d) = _
    rw [(hH.hasFDerivAt.comp z he).fderiv]
    rfl

theorem word_zero (w : List (Fin 2)) : dirDerivWord w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [dirDerivWord, ih]

variable [FiniteDimensional ℝ P]

theorem disk_mvt {U : Set P} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0:P) r ⊆ U) {f : P × PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ disk 2)) (h0 : ∀ z, f (0,z) = 0) :
    ∃ C : ℝ, ∀ p ∈ Metric.closedBall (0:P) r, ∀ z ∈ disk 1, ‖f (p,z)‖ ≤ C * ‖p‖ := by
  let K := Metric.closedBall (0:P) r ×ˢ Metric.closedBall (0:PlaneCoord) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hs : K ⊆ U ×ˢ disk 2 := Set.prod_mono hsub
    (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
  have ho : IsOpen (U ×ˢ disk 2) := hU.prod Metric.isOpen_ball
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).mono hs)
  refine ⟨C, fun p hp z hz => ?_⟩
  have hd : ∀ a ∈ K, DifferentiableAt ℝ f a :=
    fun a ha => (hf.contDiffAt (ho.mem_nhds (hs ha))).differentiableAt (by simp)
  have h1 : (p,z) ∈ K := ⟨hp,Metric.ball_subset_closedBall hz⟩
  have h2 : ((0:P),z) ∈ K := ⟨Metric.mem_closedBall_self hr.le, h1.2⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le hd hC h2 h1
  simpa [h0, Prod.norm_def] using h

private def modeSq (B : List (Fin 2) → ι → ℝ) : ℕ → ℝ
  | 0 => ∑ i, (B [] i) ^ 2
  | j + 1 => ∑ v : Fin (j+1) → Fin 2, ∑ i, (B (List.ofFn v) i) ^ 2

private theorem mode_nonneg (B : List (Fin 2) → ι → ℝ) (j : ℕ) : 0 ≤ modeSq B j := by
  cases j with
  | zero => exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ j => exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mode_bound {B : List (Fin 2) → ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {R : ℝ} {z : PlaneCoord}
    (hb : ∀ w i, ‖wordJet f w z i‖ ≤ B w i * R)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (j : ℕ)
    (he : ∀ v : Fin j → Fin 2, J (List.ofFn v) z = wordJet f (List.ofFn v) z) :
    (pieceJets 0 f J z j) ^ 2 ≤ modeSq B j * R ^ 2 := by
  have hf (w : List (Fin 2)) : frameNormSq (wordJet f w z) ≤ (∑ i, B w i ^ 2) * R ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow, ← sq_abs (wordJet f w z i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hb w i) 2
  cases j with
  | zero =>
    rw [pieceJets_zero_sq, sub_zero]
    exact hf []
  | succ j =>
    rw [pieceJets_succ_sq, modeSq, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    rw [he v]
    exact hf _

theorem compact_estimate {U : Set P} (hU : IsOpen U) (h0 : (0:P) ∈ U)
    {f : P → PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun a : P × PlaneCoord => f a.1 a.2 i) (U ×ˢ disk 2))
    (hzero : f 0 = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0:P), ∀ a, CompactSq k (f p) a → a ≤ C * ‖p‖ ^ 2 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  have hall (w : List (Fin 2)) (i : ι) :
      ∃ B : ℝ, ∀ p ∈ Metric.closedBall (0:P) r, ∀ z ∈ disk 1,
        ‖wordJet (f p) w z i‖ ≤ B * ‖p‖ := by
    apply disk_mvt hU hr hs (smooth_word (f := fun p z => f p z i) hU (hf i) w)
    intro z
    simp only [hzero, Pi.zero_apply, word_zero]
  choose B hB using hall
  let A := ∑ j ∈ Finset.range (k+1), modeSq B j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => mode_nonneg B j
  let μ := volume.restrict (disk 1)
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = volume.restrict (disk 1) from rfl, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  refine ⟨(μ univ).toReal * A, mul_nonneg ENNReal.toReal_nonneg hA, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:P) hr] with p hp
  rintro a ⟨_,J,hJ,hfin,ha⟩
  have hsmooth (i : ι) : ContDiffOn ℝ ∞ (fun z => f p z i) (disk 2) :=
    (hf i).comp (contDiffOn_const.prod contDiffOn_id) (fun z hz => ⟨hs hp,hz⟩)
  have he : ∀ᵐ z ∂μ, ∀ j ∈ (Finset.range (k+1) : Set ℕ), ∀ v : Fin j → Fin 2,
      J (List.ofFn v) z = wordJet (f p) (List.ofFn v) z := by
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro j hj
    rw [ae_all_iff]
    intro v
    apply ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2))
    exact HasCovJet.ae_unique Metric.isOpen_ball EventuallyEq.rfl hJ
      (wordJet_weak hsmooth k) _ (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [ha, zero_add, weightedIntegral]
  have hconst : Integrable (fun _ : PlaneCoord => A * ‖p‖ ^ 2) μ := integrable_const _
  refine le_trans (integral_mono_ae hfin hconst ?_) ?_
  · filter_upwards [he, ae_restrict_mem (show IsOpen (disk 1) from Metric.isOpen_ball).measurableSet]
      with z hz hmem
    simp only [mul_zero, Real.exp_zero, mul_one]
    dsimp [A]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mode_bound (fun w i => hB w i p hp z hmem) J j (hz j hj)
  · rw [integral_const, smul_eq_mul, mul_assoc]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
