import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourceApprox

/-!
# Density of smooth node-matched directions in `SobolevDirection H k p`

For `AdmissibleExponents k p` (`1 ≤ k, 1 < p, 2 < k * p`), mollifies a `W^{k,p}` section on the
normalization `N` and corrects the finitely many node discrepancies using fixed smooth bumps,
obtaining smooth directions arbitrarily close in `directionNorm H k p`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Pointwise evaluation bound on `N` from the `W^{k,p}` norm when `2 < k * p`. -/
theorem pointwise_bound_of_norm (H : Cover a) (k : ℕ) {p : ℝ} (hadm : AdmissibleExponents k p)
    (z : a.domain.curve.N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : NormSec a,
      (∀ i j, IsChartSobolev (H.core i) k (ENNReal.ofReal p) (H.components t i j) ∧
        ContinuousOn (H.components t i j) (H.core i)) →
      ‖(show V from t z)‖ ≤ C * H.norm k p (H.components t) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨i, hz_s, hy_c⟩ := H.covers z
  set y := H.coord i z
  have hzy : (H.coord i).symm y = z := (H.coord i).left_inv hz_s
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i y (subset_closure hy_c); rwa [hzy] at h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (H.isOpen i) y hy_c
  have hrel : IsChartRelCompact (Metric.ball y (r / 2)) (H.core i) :=
    ⟨(isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall,
     Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)⟩
  obtain ⟨C₀, hC₀, hest⟩ := interiorChartEstimate (H.core i) (H.isOpen i) k 0 (ENNReal.ofReal p)
    (admissible_isSobolevExponent hadm) (admissible_pointwise hadm) (Metric.ball y (r / 2)) Metric.isOpen_ball hrel
  let L_inv : (Fin H.dim → ℝ) →L[ℝ] V :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))).comp
      H.frame.symm.toContinuousLinearMap
  have hL_inv : ∀ u : V, L_inv (H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) u)) = u := by
    intro u
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z)))
        (H.frame.symm (H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) u))) = u
    rw [H.frame.symm_apply_apply]
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).1 _ hfit).mdifferentiableAt
        ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z))) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).2 _ ((chartAt V (H.center i)).map_source hfit)).mdifferentiableAt
        ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hfit))
    have hev : ((chartAt V (H.center i)).symm ∘ chartAt V (H.center i)) =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
      Filter.eventually_of_mem ((chartAt V (H.center i)).open_source.mem_nhds hfit) fun p hp => (chartAt V (H.center i)).left_inv hp
    have hcomp := mfderiv_comp (a.u (a.domain.curve.ν z)) hmd2 hmd1
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    exact DFunLike.congr_fun hcomp.symm u
  refine ⟨(‖L_inv‖ + 1) * C₀, by positivity, fun t ht => ?_⟩
  have hvec : (show V from t z) = L_inv (fun j => H.components t i j y) := by
    have h1 : (fun j => H.components t i j y) =
        H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z)) (t z)) := by
      funext j; unfold Cover.components; dsimp only; rw [hzy]
    rw [h1, hL_inv]
  have hy_cl : y ∈ closure (Metric.ball y (r / 2)) := subset_closure (Metric.mem_ball_self (half_pos hr))
  have hnn : 0 ≤ H.norm k p (H.components t) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hpi : ‖(fun j => H.components t i j y)‖ ≤ C₀ * H.norm k p (H.components t) := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₀.le hnn)]
    intro j
    have h1 := (hest (H.components t i j) (ht i j).1 (by exact_mod_cast contDiffOn_zero.mpr (ht i j).2) y hy_cl).1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    unfold Cover.norm
    exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (H.core i) k (ENNReal.ofReal p) (H.components t i j₁))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (H.core i₁) k (ENNReal.ofReal p) (H.components t i₁ j₁))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
  calc ‖(show V from t z)‖ = ‖L_inv (fun j => H.components t i j y)‖ := by rw [hvec]
    _ ≤ ‖L_inv‖ * ‖(fun j => H.components t i j y)‖ := L_inv.le_opNorm _
    _ ≤ (‖L_inv‖ + 1) * (C₀ * H.norm k p (H.components t)) := by
        nlinarith [norm_nonneg L_inv, norm_nonneg (fun j => H.components t i j y)]
    _ = (‖L_inv‖ + 1) * C₀ * H.norm k p (H.components t) := by ring

/-- Fixed smooth bump section supported near `z₁`, equal to `vec` at `z₁` and `0` on `S \ {z₁}`. -/
theorem node_bump_section (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {S : Set a.domain.curve.N} (hS : S.Finite) {z₁ : a.domain.curve.N} :
    ∃ (bump : V → NormSec a) (C : ℝ), 0 < C ∧
      (∀ vec i j, ContDiffOn ℝ ∞ (H.components (bump vec) i j) (H.core i)) ∧
      (∀ vec i j, IsChartSobolev (H.core i) k (ENNReal.ofReal p) (H.components (bump vec) i j)) ∧
      (∀ vec, (bump vec z₁ : V) = vec) ∧
      (∀ vec, ∀ z ∈ S, z ≠ z₁ → bump vec z = 0) ∧
      (∀ vec, H.norm k p (H.components (bump vec)) ≤ C * ‖vec‖) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  obtain ⟨i, hz_s, hy_c⟩ := H.covers z₁
  set y₁ := H.coord i z₁
  have hzy₁ : (H.coord i).symm y₁ = z₁ := (H.coord i).left_inv hz_s
  have hfit : a.u (a.domain.curve.ν z₁) ∈ (chartAt V (H.center i)).source := by
    have h := H.fits i y₁ (subset_closure hy_c); rwa [hzy₁] at h
  have hU_open : IsOpen (H.core i ∩ (H.coord i).symm ⁻¹' (S \ {z₁})ᶜ) := by
    have h1 := (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target
      ((hS.subset (Set.diff_subset (s := S) (t := {z₁}))).isClosed.isOpen_compl)
    have heq : H.core i ∩ (H.coord i).symm ⁻¹' (S \ {z₁})ᶜ =
        H.core i ∩ ((H.coord i).target ∩ (H.coord i).symm ⁻¹' (S \ {z₁})ᶜ) := by
      ext y; constructor
      · rintro ⟨hyc, hyS⟩; exact ⟨hyc, (H.compact i).2 (subset_closure hyc), hyS⟩
      · rintro ⟨hyc, -, hyS⟩; exact ⟨hyc, hyS⟩
    rw [heq]; exact (H.isOpen i).inter h1
  have hy₁U : y₁ ∈ H.core i ∩ (H.coord i).symm ⁻¹' (S \ {z₁})ᶜ :=
    ⟨hy_c, fun h => by rw [hzy₁] at h; exact h.2 rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open y₁ hy₁U
  let φ : ContDiffBump y₁ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let K : Set PlaneCoord := Metric.closedBall y₁ (r / 2)
  have hK_comp : IsCompact K := isCompact_closedBall y₁ (r / 2)
  have hK_sub : K ⊆ H.core i ∩ (H.coord i).symm ⁻¹' (S \ {z₁})ᶜ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK_core : K ⊆ H.core i := fun y hy => (hK_sub hy).1
  let L_fwd : V →L[ℝ] (Fin H.dim → ℝ) :=
    H.frame.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z₁)))
  let bump : V → NormSec a := fun vec => reconstructDir H i (fun j y => φ y * L_fwd vec j)
  have hφ_supp : ∀ (vec : V) (j : Fin H.dim), ∀ y ∉ K, φ y * L_fwd vec j = 0 := fun vec j y hy => by
    have h0 : φ y = 0 := by
      by_contra hne
      exact hy (Metric.ball_subset_closedBall (φ.support_eq ▸ Function.mem_support.2 hne))
    simp [h0]
  have hφ_sob : IsChartSobolev (H.core i) k p' φ :=
    (isChartSobolev_of_contDiffOn isOpen_univ (H.isOpen i) ⟨(H.compact i).1, Set.subset_univ _⟩ hp
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).1
  choose Ctr hCtr_pos hCtr using fun i' => supported_dir_norm_le H i i' hK_comp hK_core k hp
  let C_tot : ℝ := (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') *
      (H.dim : ℝ) * (chartSobolevNorm (H.core i) k p' φ + 1) * (‖L_fwd‖ + 1) + 1
  have hC_pos : 0 < C_tot := by
    have h1 : 0 ≤ ∑ i' : Fin H.count, Ctr i' := Finset.sum_nonneg fun i' _ => (hCtr_pos i').le
    have h2 : 0 ≤ chartSobolevNorm (H.core i) k p' φ := ENNReal.toReal_nonneg
    positivity
  have hsob_i : ∀ (vec : V) (j : Fin H.dim), IsChartSobolev (H.core i) k p' (H.components (bump vec) i j) := fun vec j => by
    have hae : (fun y => L_fwd vec j * φ y) =ᵐ[volume.restrict (H.core i)] H.components (bump vec) i j :=
      (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
        rw [components_reconstructDir H i _ hy j, mul_comm])
    obtain ⟨G, hG⟩ := hφ_sob
    exact (chartCalculus.1 (H.core i) (H.isOpen i) k p' hp _ _ hae ⟨_, smulJet (H.core i) k p' (L_fwd vec j) φ G hG⟩).1
  refine ⟨bump, C_tot, hC_pos, fun vec => ?_, fun vec i' j' =>
      (hCtr i' (bump vec) (fun z hz => reconstructDir_supp H i (hφ_supp vec) hz) (hsob_i vec) j').1,
    fun vec => ?_, fun vec z hz hne => ?_, fun vec => ?_⟩
  · exact smooth_sec_of_chart_supported H i hK_comp hK_core (fun z hz => reconstructDir_supp H i (hφ_supp vec) hz) fun j =>
      ((φ.contDiff.mul contDiff_const).contDiffOn.mono (Set.subset_univ _)).congr fun y hy =>
        components_reconstructDir H i _ hy j
  · have hφ1 : φ y₁ = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) (a.u (a.domain.curve.ν z₁)) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).1 _ hfit).mdifferentiableAt
        ((chartAt V (H.center i)).open_source.mem_nhds hfit)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)).symm ((chartAt V (H.center i)) (a.u (a.domain.curve.ν z₁))) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).2 _ ((chartAt V (H.center i)).map_source hfit)).mdifferentiableAt
        ((chartAt V (H.center i)).open_target.mem_nhds ((chartAt V (H.center i)).map_source hfit))
    have hev : ((chartAt V (H.center i)).symm ∘ chartAt V (H.center i)) =ᶠ[𝓝 (a.u (a.domain.curve.ν z₁))] id :=
      Filter.eventually_of_mem ((chartAt V (H.center i)).open_source.mem_nhds hfit) fun p hp => (chartAt V (H.center i)).left_inv hp
    have hcomp := mfderiv_comp (a.u (a.domain.curve.ν z₁)) hmd2 hmd1
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    simp only [bump, reconstructDir, hz_s, show H.coord i z₁ = y₁ from rfl, hy_c, and_self, ↓reduceIte,
      hφ1, one_mul, L_fwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      H.frame.symm_apply_apply]
    exact DFunLike.congr_fun hcomp.symm vec
  · refine reconstructDir_supp H i (hφ_supp vec) fun hm => ?_
    obtain ⟨y, hyK, hyz⟩ := hm
    have := (hK_sub hyK).2
    rw [Set.mem_preimage, hyz] at this
    exact this ⟨hz, hne⟩
  · have hnorm_j : ∀ j, chartSobolevNorm (H.core i) k p' (H.components (bump vec) i j) ≤
        chartSobolevNorm (H.core i) k p' φ * (‖L_fwd‖ * ‖vec‖) := fun j => by
      have hae : (fun y => L_fwd vec j * φ y) =ᵐ[volume.restrict (H.core i)] H.components (bump vec) i j :=
        (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
          rw [components_reconstructDir H i _ hy j, mul_comm])
      have ⟨G, hG⟩ := hφ_sob
      have hsm : IsChartSobolev (H.core i) k p' (fun y => L_fwd vec j * φ y) :=
        ⟨_, smulJet (H.core i) k p' (L_fwd vec j) φ G hG⟩
      rw [← (chartCalculus.1 (H.core i) (H.isOpen i) k p' hp _ _ hae hsm).2.2,
        chartNorm_smul (H.core i) (H.isOpen i) k p' hp (L_fwd vec j) φ hφ_sob]
      have hlj : |L_fwd vec j| ≤ ‖L_fwd‖ * ‖vec‖ :=
        (norm_le_pi_norm (L_fwd vec) j).trans (L_fwd.le_opNorm vec)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlj ENNReal.toReal_nonneg
    have hsum_i : ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (H.components (bump vec) i j) ≤
        (H.dim : ℝ) * (chartSobolevNorm (H.core i) k p' φ * (‖L_fwd‖ * ‖vec‖)) := by
      calc _ ≤ ∑ _j : Fin H.dim, chartSobolevNorm (H.core i) k p' φ * (‖L_fwd‖ * ‖vec‖) :=
            Finset.sum_le_sum fun j _ => hnorm_j j
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    calc H.norm k p (H.components (bump vec))
        ≤ ∑ i' : Fin H.count, ∑ _j' : Fin H.dim, Ctr i' *
            ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (H.components (bump vec) i j) :=
          Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ =>
            (hCtr i' (bump vec) (fun z hz => reconstructDir_supp H i (hφ_supp vec) hz) (hsob_i vec) j').2
      _ = (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') *
            ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (H.components (bump vec) i j) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') *
            ((H.dim : ℝ) * (chartSobolevNorm (H.core i) k p' φ * (‖L_fwd‖ * ‖vec‖))) := by
          have h1 : 0 ≤ ∑ i' : Fin H.count, Ctr i' := Finset.sum_nonneg fun i' _ => (hCtr_pos i').le
          exact mul_le_mul_of_nonneg_left hsum_i (by positivity)
      _ ≤ C_tot * ‖vec‖ := by
          have h1 : 0 ≤ ∑ i' : Fin H.count, Ctr i' := Finset.sum_nonneg fun i' _ => (hCtr_pos i').le
          have h2 : 0 ≤ chartSobolevNorm (H.core i) k p' φ := ENNReal.toReal_nonneg
          have h3 : 0 ≤ ‖L_fwd‖ := norm_nonneg _
          have h4 : 0 ≤ ‖vec‖ := norm_nonneg _
          have hcoef : (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') * (H.dim : ℝ) *
              chartSobolevNorm (H.core i) k p' φ * ‖L_fwd‖ ≤ C_tot := by
            have hle1 : chartSobolevNorm (H.core i) k p' φ * ‖L_fwd‖ ≤
                (chartSobolevNorm (H.core i) k p' φ + 1) * (‖L_fwd‖ + 1) := by nlinarith
            have hle2 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') * (H.dim : ℝ))
            dsimp only [C_tot]; linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef h4
          linarith

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
