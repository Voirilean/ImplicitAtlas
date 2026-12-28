import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.PathInterp2

/-!
# Uniform spectral gap on a compact parameter space and 2D path contraction
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology MeasureTheory Metric Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

section PosInvSqrt2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isUnit_q_of_pos2 {P : V →L[ℝ] V} (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) (θ : ℝ) :
    IsUnit (cos θ ^ 2 • P + sin θ ^ 2 • (1 : V →L[ℝ] V)) := by
  set T : V →L[ℝ] V := cos θ ^ 2 • P + sin θ ^ 2 • (1 : V →L[ℝ] V) with hT
  have hker : ∀ u, T u = 0 → u = 0 := by
    intro u h0
    by_contra hu
    have h1 : ⟪T u, u⟫ = cos θ ^ 2 * ⟪P u, u⟫ + sin θ ^ 2 * ⟪u, u⟫ := by
      have h2 : T u = cos θ ^ 2 • P u + sin θ ^ 2 • u := rfl
      rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have huu : 0 < ⟪u, u⟫ :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.2 hu))
    have h3 : 0 < cos θ ^ 2 * ⟪P u, u⟫ + sin θ ^ 2 * ⟪u, u⟫ := by
      rcases eq_or_ne (sin θ) 0 with h4 | h4
      · have h5 : cos θ ^ 2 = 1 := by
          have h6 := sin_sq_add_cos_sq θ; rw [h4] at h6; simpa using h6
        rw [h4, h5]; simpa using hPpos u hu
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hPpos u hu).le)
          (mul_pos (by positivity) huu)
    rw [← h1, h0, inner_zero_left] at h3
    exact lt_irrefl _ h3
  have inj : Function.Injective T.toLinearMap := by
    intro u v huv
    have h7 : T (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.2 huv
    exact sub_eq_zero.1 (hker _ h7)
  let e : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo T.toLinearMap inj).toContinuousLinearEquiv
  refine ⟨⟨T, (e.symm : V →L[ℝ] V), ?_, ?_⟩, rfl⟩
  · ext v; exact e.apply_symm_apply v
  · ext v; exact e.symm_apply_apply v

private theorem isUnit_qMap_of_pos2 {P : V →L[ℝ] V} (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) :
    IsUnit (qMap P) := by
  have hu : ∀ θ : ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, IsUnit (qMap P θ) :=
    fun θ => isUnit_q_of_pos2 hPpos θ
  have hc : Continuous fun θ => Ring.inverse (qMap P θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    obtain ⟨u, hu'⟩ := hu θ
    have h1 : ContinuousAt Ring.inverse (qMap P θ) := hu' ▸ NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (g := Ring.inverse) h1 (qMap P).continuous.continuousAt
  refine ⟨⟨qMap P, ⟨_, hc⟩, ?_, ?_⟩, rfl⟩
  · exact ContinuousMap.ext fun θ => Ring.mul_inverse_cancel _ (hu θ)
  · exact ContinuousMap.ext fun θ => Ring.inverse_mul_cancel _ (hu θ)

private theorem invSqrt_pos_props2 {P : V →L[ℝ] V}
    (hPsym : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) (hPpos : ∀ u, u ≠ 0 → 0 < ⟪P u, u⟫) :
    (∀ u v, ⟪P (invSqrt P u), invSqrt P v⟫ = ⟪u, v⟫) ∧ Function.Bijective (invSqrt P) := by
  have hT : P.toLinearMap.IsSymmetric := hPsym
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ V) rfl
  let μ := hT.eigenvalues (n := Module.finrank ℝ V) rfl
  have heig : ∀ i, P (b i) = μ i • b i := fun i =>
    hT.apply_eigenvectorBasis (n := Module.finrank ℝ V) rfl i
  have horth : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have hμ : ∀ i, 0 < μ i := by
    intro i
    have h1 : ⟪P (b i), b i⟫ = μ i := by
      rw [heig i, real_inner_smul_left, horth i i, if_pos rfl, mul_one]
    rw [← h1]; exact hPpos _ (b.orthonormal.ne_zero i)
  have hinv_apply : ∀ θ : ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle,
      Ring.inverse (qMap P) θ = Ring.inverse (qMap P θ) := by
    intro θ
    have h1 : qMap P * Ring.inverse (qMap P) = 1 :=
      Ring.mul_inverse_cancel (qMap P) (isUnit_qMap_of_pos2 hPpos)
    have h2 : qMap P θ * Ring.inverse (qMap P) θ = 1 :=
      congrArg (fun f : C(ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, V →L[ℝ] V) => f θ) h1
    have h3 : IsUnit (qMap P θ) := isUnit_q_of_pos2 hPpos θ
    calc Ring.inverse (qMap P) θ
        = (Ring.inverse (qMap P θ) * qMap P θ) * Ring.inverse (qMap P) θ := by
          rw [Ring.inverse_mul_cancel _ h3, one_mul]
      _ = Ring.inverse (qMap P θ) := by rw [mul_assoc, h2, mul_one]
  have hRb : ∀ i, invSqrt P (b i) = (√(μ i))⁻¹ • b i := by
    intro i
    have hE : ∀ t : ℝ, 0 < cos t ^ 2 * μ i + sin t ^ 2 := fun t => by
      rcases eq_or_ne (sin t) 0 with h0 | h0
      · have h1 : cos t ^ 2 = 1 := by have h2 := sin_sq_add_cos_sq t; rw [h0] at h2; simpa using h2
        rw [h0, h1]; simpa using hμ i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hμ i).le) (by positivity)
    have hpt : ∀ t ∈ uIcc (0 : ℝ) (π / 2),
        ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend
          (Ring.inverse (qMap P)) t (b i) = (cos t ^ 2 * μ i + sin t ^ 2)⁻¹ • b i := by
      intro t ht
      rw [uIcc_of_le half_pi_nonneg] at ht
      unfold ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend
      rw [projIcc_of_mem half_pi_nonneg ht, hinv_apply, qMap_apply]
      set Q : V →L[ℝ] V := cos t ^ 2 • P + sin t ^ 2 • (1 : V →L[ℝ] V)
      have hQv : Q (b i) = (cos t ^ 2 * μ i + sin t ^ 2) • b i := by
        change cos t ^ 2 • P (b i) + sin t ^ 2 • b i = _
        rw [heig i, smul_smul, add_smul]
      have h3 : Ring.inverse Q (Q (b i)) = b i :=
        congrArg (fun A : V →L[ℝ] V => A (b i)) (Ring.inverse_mul_cancel Q (isUnit_q_of_pos2 hPpos t))
      rw [hQv, _root_.map_smul] at h3
      exact (eq_inv_smul_iff₀ (hE t).ne').2 h3
    have hint : IntervalIntegrable
        (ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.extend (Ring.inverse (qMap P)))
        MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
    have h5 : integ (Ring.inverse (qMap P)) (b i) = (π / 2 / √(μ i)) • b i := by
      rw [integ_apply, ContinuousLinearMap.intervalIntegral_apply hint,
        intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const,
        angle_integral (hμ i)]
    unfold invSqrt
    rw [ContinuousLinearMap.smul_apply, h5, smul_smul]
    congr 1
    have h6 : √(μ i) ≠ 0 := (sqrt_pos.2 (hμ i)).ne'
    field_simp
  have hmet : ∀ u v, ⟪P (invSqrt P u), invSqrt P v⟫ = ⟪u, v⟫ := by
    intro u v
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, _root_.map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hRb j, hRb i, _root_.map_smul, heig j, smul_smul, real_inner_smul_left,
      real_inner_smul_right, horth j i]
    split_ifs with hji
    · subst hji
      have h1 : (√(μ j))⁻¹ * ((√(μ j))⁻¹ * μ j) = 1 := by
        have hsq : √(μ j) * √(μ j) = μ j := mul_self_sqrt (hμ j).le
        rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (hμ j).ne']
      rw [mul_one, mul_one, mul_comm ((√(μ j))⁻¹ * μ j), h1, mul_one]
    · simp
  have hinj : Function.Injective (invSqrt P).toLinearMap := by
    intro u v huv
    have h0 : invSqrt P (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.2 huv
    have h1 := hmet (u - v) (u - v)
    rw [h0, map_zero, inner_zero_left] at h1
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h1.symm)
  exact ⟨hmet, hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end PosInvSqrt2

section UniformGap

variable {T : FloerTarget}

private theorem lp_norm_le_of_ae_mul2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : OrbitL2 V} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ θ ∂orbitMeasure, ‖f θ‖ ≤ c * ‖g θ‖) :
    ‖f‖ ≤ c * ‖g‖ := by
  have h1 : ‖f‖ = (eLpNorm f 2 orbitMeasure).toReal := Lp.norm_def f
  have h2 : ‖c • g‖ = (eLpNorm (c • g) 2 orbitMeasure).toReal := Lp.norm_def (c • g)
  have h3 : eLpNorm f 2 orbitMeasure ≤ eLpNorm (c • g) 2 orbitMeasure := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [h, Lp.coeFn_smul c g] with θ hθ hsm
    rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    exact hθ
  calc ‖f‖ = (eLpNorm f 2 orbitMeasure).toReal := h1
    _ ≤ (eLpNorm (c • g) 2 orbitMeasure).toReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h3
    _ = ‖c • g‖ := h2.symm
    _ = c * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hc]

set_option maxHeartbeats 800000 in
private theorem local_gap_of_continuous_CS_compact {Λ : Type*} [TopologicalSpace Λ] [CompactSpace Λ]
    {p : FloerEnd T} (J : Λ → AlmostComplexStructure T.I T.M)
    {n : ℕ} [hnt : Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hn : n = Module.finrank ℝ T.E)
    (Fr : ∀ a : Λ, p.Frame (J a) n)
    (hFr_nd : ∀ a, (Fr a).nonDegenerate)
    (C S : Λ × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hC_cont : Continuous C) (hS_cont : Continuous S)
    (hC_apply : ∀ a θ v, C (a, θ) v = (Fr a).complex θ v)
    (hC_iso : ∀ a θ v, ‖C (a, θ) v‖ = ‖v‖)
    (hS_spec : ∀ a θ v,
      deriv (fun r => (Fr a).transport r v) θ = S (a, θ) ((Fr a).transport θ v))
    (a₀ : Λ) :
    ∃ W : Set Λ, IsOpen W ∧ a₀ ∈ W ∧ ∃ g₀ > 0, g₀ < 1 ∧ ∀ a ∈ W, p.avoids (J a) g₀ := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : SecondCountableTopology T.M := by
    haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
    haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M
  let V := EuclideanSpace ℝ (Fin n)
  have hb₀ := transportBijective T.I T.boundaryless (Fr a₀)
  obtain ⟨-, A₀, hA₀, -, hgap₀⟩ := spectralClaim T.I T.boundaryless (Fr a₀) hb₀
  obtain ⟨gap₀, hgap₀_spec, hbound₀⟩ := hgap₀ hnt (hFr_nd a₀)
  have hgap₀_pos : 0 < gap₀ := hgap₀_spec.1
  have hK_comp : IsCompact ((univ : Set Λ) ×ˢ Icc (0 : ℝ) 1) := isCompact_univ.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (continuous_norm.comp hS_cont).continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hS_le : ∀ a : Λ, ∀ θ ∈ Icc (0 : ℝ) 1, ‖S (a, θ)‖ ≤ M := by
    intro a θ hθ
    have h1 := hM₀ (a, θ) ⟨mem_univ _, hθ⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  set ε₁ : ℝ := min (1 / 2) (gap₀ / (8 * (M + 1)))
  set ε₂ : ℝ := gap₀ / 8
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₂_pos : 0 < ε₂ := by positivity
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖C (a, θ) - C (a₀, θ)‖ < ε₁ ∧
        ‖(C (a, θ)).comp (S (a, θ)) - (C (a₀, θ)).comp (S (a₀, θ))‖ < ε₂ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hc1 : ContinuousAt (fun z : Λ × ℝ => ‖C z - C (a₀, z.2)‖) (a₀, θ) :=
      continuous_norm.continuousAt.comp
        (hC_cont.continuousAt.sub
          (hC_cont.continuousAt.comp (continuousAt_const.prod continuousAt_snd)))
    have hCS_cont : Continuous (fun z : Λ × ℝ => (C z).comp (S z)) :=
      hC_cont.clm_comp hS_cont
    have hc2 : ContinuousAt
        (fun z : Λ × ℝ => ‖(C z).comp (S z) - (C (a₀, z.2)).comp (S (a₀, z.2))‖) (a₀, θ) :=
      continuous_norm.continuousAt.comp
        (hCS_cont.continuousAt.sub
          (hCS_cont.continuousAt.comp (continuousAt_const.prod continuousAt_snd)))
    exact (hc1.eventually (Iio_mem_nhds (by simpa using hε₁_pos))).and
      (hc2.eventually (Iio_mem_nhds (by simpa using hε₂_pos)))
  obtain ⟨W, hW_sub, hW_open, ha₀W⟩ := mem_nhds_iff.1 hev
  refine ⟨W, hW_open, ha₀W, min (gap₀ / 3) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun a haW => ?_⟩
  have hclose := hW_sub haW
  intro n' G' u val hu hgraph
  have hn' : n' = n := by
    have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n')) = Module.finrank ℝ T.E :=
      (G'.frame 0).toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace_fin] at h
    exact h.trans hn.symm
  subst hn'
  obtain ⟨u0, hu0, hgr⟩ := eigen_change T.boundaryless (Fr a) G' p.smooth u val hu hgraph
  obtain ⟨w, hw, hae⟩ := hgr
  have hCa₀_cont : Continuous (fun θ => C (a₀, θ)) :=
    hC_cont.comp (continuous_const.prod_mk continuous_id)
  have hCSa₀_cont : Continuous (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) :=
    (hC_cont.clm_comp hS_cont).comp (continuous_const.prod_mk continuous_id)
  let z₀ : OrbitL2 V := mulLp (fun θ => C (a₀, θ)) hCa₀_cont w -
    mulLp (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) hCSa₀_cont u0.val
  have hz₀_graph : (Fr a₀).graph u0.val z₀ := by
    refine ⟨w, hw, ?_⟩
    filter_upwards [Lp.coeFn_sub (mulLp (fun θ => C (a₀, θ)) hCa₀_cont w)
        (mulLp (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) hCSa₀_cont u0.val),
      coe_mulLp (fun θ => C (a₀, θ)) hCa₀_cont w,
      coe_mulLp (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) hCSa₀_cont u0.val] with θ hsub hm1 hm2
    obtain ⟨v, hv⟩ := (hb₀ θ).2 (u0.val θ)
    refine ⟨v, hv, ?_⟩
    rw [hsub, Pi.sub_apply, hm1, hm2, hS_spec a₀ θ v, hv, ← hC_apply a₀ θ]
    simp [map_sub]
  have hA₀u0 : A₀ u0 = z₀ := (hA₀.2 u0 z₀).mp hz₀_graph
  have hae_Icc : ∀ᵐ θ ∂orbitMeasure, θ ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => Ioc_subset_Icc_self hθ
  have hdiff_ae : ∀ᵐ θ ∂orbitMeasure,
      ‖(z₀ - val • u0.val) θ‖ ≤ (ε₁ * (|val| + M) + ε₂) * ‖u0.val θ‖ := by
    filter_upwards [hae, hae_Icc,
      Lp.coeFn_sub z₀ (val • u0.val),
      Lp.coeFn_sub (mulLp (fun θ => C (a₀, θ)) hCa₀_cont w)
        (mulLp (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) hCSa₀_cont u0.val),
      coe_mulLp (fun θ => C (a₀, θ)) hCa₀_cont w,
      coe_mulLp (fun θ => (C (a₀, θ)).comp (S (a₀, θ))) hCSa₀_cont u0.val,
      Lp.coeFn_smul val u0.val] with θ hθ hθIcc hsub1 hsub2 hm1 hm2 hsm
    obtain ⟨v, hv, hz⟩ := hθ
    rw [hS_spec a θ v, hv, ← hC_apply a θ] at hz
    have hnorm_wS : ‖w θ - S (a, θ) (u0.val θ)‖ = |val| * ‖u0.val θ‖ := by
      have h1 := hC_iso a θ (w θ - S (a, θ) (u0.val θ))
      rw [← hz, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs] at h1
      exact h1.symm
    have hw_le : ‖w θ‖ ≤ (|val| + M) * ‖u0.val θ‖ := by
      have htri : ‖w θ‖ ≤ ‖w θ - S (a, θ) (u0.val θ)‖ + ‖S (a, θ) (u0.val θ)‖ := by
        simpa using norm_add_le (w θ - S (a, θ) (u0.val θ)) (S (a, θ) (u0.val θ))
      have hSθ : ‖S (a, θ) (u0.val θ)‖ ≤ M * ‖u0.val θ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hS_le a θ hθIcc) (norm_nonneg _))
      linarith
    have hrewrite : (z₀ - val • u0.val) θ =
        (C (a₀, θ) - C (a, θ)) (w θ) -
          ((C (a₀, θ)).comp (S (a₀, θ)) - (C (a, θ)).comp (S (a, θ))) (u0.val θ) := by
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hm1, hm2, hz]
      simp [map_sub]; abel
    rw [hrewrite]
    have hc1 : ‖C (a₀, θ) - C (a, θ)‖ ≤ ε₁ := by rw [norm_sub_rev]; exact (hclose θ hθIcc).1.le
    have hc2 : ‖(C (a₀, θ)).comp (S (a₀, θ)) - (C (a, θ)).comp (S (a, θ))‖ ≤ ε₂ := by
      rw [norm_sub_rev]; exact (hclose θ hθIcc).2.le
    have hb1 : ‖(C (a₀, θ) - C (a, θ)) (w θ)‖ ≤ ε₁ * ((|val| + M) * ‖u0.val θ‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hc1 hw_le (norm_nonneg _) hε₁_pos.le)
    have hb2 : ‖((C (a₀, θ)).comp (S (a₀, θ)) - (C (a, θ)).comp (S (a, θ))) (u0.val θ)‖ ≤
        ε₂ * ‖u0.val θ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
    have htri := norm_sub_le ((C (a₀, θ) - C (a, θ)) (w θ))
      (((C (a₀, θ)).comp (S (a₀, θ)) - (C (a, θ)).comp (S (a, θ))) (u0.val θ))
    nlinarith
  have hc_nn : 0 ≤ ε₁ * (|val| + M) + ε₂ := by positivity
  have hnorm_diff : ‖z₀ - val • u0.val‖ ≤ (ε₁ * (|val| + M) + ε₂) * ‖u0.val‖ :=
    lp_norm_le_of_ae_mul2 hc_nn hdiff_ae
  have hlb : gap₀ * ‖u0.val‖ ≤ ‖z₀‖ := by rw [← hA₀u0]; exact hbound₀ u0
  have hub : ‖z₀‖ ≤ |val| * ‖u0.val‖ + (ε₁ * (|val| + M) + ε₂) * ‖u0.val‖ := by
    have h1 : ‖z₀‖ ≤ ‖val • u0.val‖ + ‖z₀ - val • u0.val‖ := by
      simpa using norm_add_le (val • u0.val) (z₀ - val • u0.val)
    rw [norm_smul, Real.norm_eq_abs] at h1; linarith
  have hcancel : gap₀ ≤ (1 + ε₁) * |val| + ε₁ * M + ε₂ :=
    le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.2 hu0)
  have hε₁_le1 : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁M : ε₁ * M ≤ gap₀ / 8 := by
    have h1 : ε₁ ≤ gap₀ / (8 * (M + 1)) := min_le_right _ _
    have h2 : ε₁ * (M + 1) ≤ gap₀ / 8 := by
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      calc ε₁ * (M + 1) ≤ (gap₀ / (8 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_right h1 hM1.le
        _ = gap₀ / 8 := by field_simp; ring
    nlinarith [hε₁_pos]
  have ha_lb : gap₀ / 2 ≤ |val| := by
    have hε₂_eq : ε₂ = gap₀ / 8 := rfl
    nlinarith [abs_nonneg val]
  have hmin : min (gap₀ / 3) (1 / 2) ≤ gap₀ / 3 := min_le_left _ _
  linarith

private theorem coeff_smooth_cont_deriv {Λ : Type} [TopologicalSpace Λ]
    (p : FloerEnd T) (J : Λ → AlmostComplexStructure T.I T.M)
    {Jinit : AlmostComplexStructure T.I T.M} {n : ℕ} (Fr₀ : p.Frame Jinit n)
    (hJslice : ∀ (a : Λ) (x₀ : T.M),
      ContDiffOn ℝ ∞ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J a) x₀ (0, y))
        (extChartAt T.I x₀).target)
    (hJcont0 : ∀ x₀ : T.M, ContinuousOn
      (fun z : Λ × T.E => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, z.2))
      (univ ×ˢ (extChartAt T.I x₀).target))
    (hJcont1 : ∀ x₀ : T.M, ContinuousOn
      (fun z : Λ × T.E => fderiv ℝ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y)) z.2)
      (univ ×ˢ (extChartAt T.I x₀).target))
    (u v : EuclideanSpace ℝ (Fin n)) :
    (∀ a : Λ, ContDiff ℝ ∞ (fun θ : ℝ =>
      T.σ.omega (p.loop (θ : FloerTime)) (Fr₀.frame θ u) ((J a).endo (p.loop (θ : FloerTime)) (Fr₀.frame θ v)))) ∧
    Continuous (fun z : Λ × ℝ =>
      T.σ.omega (p.loop (z.2 : FloerTime)) (Fr₀.frame z.2 u) ((J z.1).endo (p.loop (z.2 : FloerTime)) (Fr₀.frame z.2 v))) ∧
    Continuous (fun z : Λ × ℝ =>
      deriv (fun θ : ℝ =>
        T.σ.omega (p.loop (θ : FloerTime)) (Fr₀.frame θ u) ((J z.1).endo (p.loop (θ : FloerTime)) (Fr₀.frame θ v))) z.2) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let γ : ℝ → T.M := fun θ => p.loop (θ : FloerTime)
  have hloc : ∀ (θ₀ : ℝ),
      ∃ (U : Set ℝ), IsOpen U ∧ θ₀ ∈ U ∧
        (∀ a : Λ, ContDiffOn ℝ ∞ (fun θ : ℝ =>
          T.σ.omega (γ θ) (Fr₀.frame θ u) ((J a).endo (γ θ) (Fr₀.frame θ v))) U) ∧
        ContinuousOn (fun z : Λ × ℝ =>
          T.σ.omega (γ z.2) (Fr₀.frame z.2 u) ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) (univ ×ˢ U) ∧
        ContinuousOn (fun z : Λ × ℝ =>
          deriv (fun θ : ℝ =>
            T.σ.omega (γ θ) (Fr₀.frame θ u) ((J z.1).endo (γ θ) (Fr₀.frame θ v))) z.2) (univ ×ˢ U) := by
    intro θ₀
    set x₀ := γ θ₀
    set φ := extChartAt T.I x₀
    set U : Set ℝ := (fun θ => γ θ) ⁻¹' φ.source
    have hUo : IsOpen U := (isOpen_extChartAt_source x₀).preimage p.smooth.continuous
    have hθ₀U : θ₀ ∈ U := mem_extChartAt_source x₀
    have hγφ : ContDiffOn ℝ ∞ (fun θ => φ (γ θ)) U := by
      intro θ hθ
      have hθ' : γ θ ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I]
      have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ (γ θ) := contMDiffAt_extChartAt' hθ'
      exact (h1.comp θ (p.smooth θ)).contDiffAt.contDiffWithinAt
    have hΦ : ∀ w : EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ ∞ (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ w)) U := by
      intro w θ hθ
      have hsec : ContMDiffAt 𝓘(ℝ, ℝ) T.I.tangent ∞
          (fun r : ℝ => (⟨γ r, Fr₀.frame r w⟩ : TangentBundle T.I T.M)) θ := Fr₀.frameSmooth w θ
      have htriv : ContMDiffAt T.I.tangent (T.I.prod 𝓘(ℝ, T.E)) ∞
          (trivializationAt T.E (TangentSpace T.I) x₀) ⟨γ θ, Fr₀.frame θ w⟩ :=
        (trivializationAt T.E (TangentSpace T.I) x₀).contMDiffOn.contMDiffAt
          ((trivializationAt T.E (TangentSpace T.I) x₀).open_source.mem_nhds
            (by change γ θ ∈ (chartAt T.B x₀).source; rwa [← extChartAt_source T.I]))
      have hsm := (htriv.comp θ hsec).snd.contDiffAt
      refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hUo.mem_nhds hθ] with r hr
      exact (triv_snd T.I x₀ hr _).symm
    have hΦu := hΦ u
    have hΦv := hΦ v
    have hW : ContDiffOn ℝ ∞ (fun θ => omegaChartCLM2 (T := T) x₀ (φ (γ θ))) U :=
      (contDiffOn_omegaChartCLM2 x₀).comp hγφ fun θ hθ => φ.map_source hθ
    have heq_chart : ∀ (a : Λ) (θ : ℝ), θ ∈ U →
        T.σ.omega (γ θ) (Fr₀.frame θ u) ((J a).endo (γ θ) (Fr₀.frame θ v)) =
          omegaChartCLM2 (T := T) x₀ (φ (γ θ))
            (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ u))
            (acChartCLM2 (T := T) (fun _ : ℝ => J a) x₀ (0, φ (γ θ))
              (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v))) := by
      intro a θ hθ
      have hback : φ.symm (φ (γ θ)) = γ θ := φ.left_inv hθ
      have hid : ∀ w : T.E,
          mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ θ)) (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) w) = w :=
        fun w => (chartEquiv T.I x₀ hθ).symm_apply_apply w
      symm
      change T.σ.omega (φ.symm (φ (γ θ)))
          (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ θ)) (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ u)))
          (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ θ))
            (mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ (γ θ)))
              ((J a).endo (φ.symm (φ (γ θ)))
                (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ (γ θ))
                  (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v)))))) = _
      rw [hid, hid, hback]
      exact congrArg _ (hid _)
    let A_fun : ℝ → T.E →L[ℝ] ℝ := fun θ =>
      omegaChartCLM2 (T := T) x₀ (φ (γ θ)) (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ u))
    have hA_sm : ContDiffOn ℝ ∞ A_fun U := hW.clm_apply hΦu
    have hJa_sm : ∀ a : Λ, ContDiffOn ℝ ∞
        (fun θ => acChartCLM2 (T := T) (fun _ : ℝ => J a) x₀ (0, φ (γ θ))) U := fun a =>
      (hJslice a x₀).comp hγφ fun θ hθ => φ.map_source hθ
    have hslice_sm : ∀ a : Λ, ContDiffOn ℝ ∞ (fun θ : ℝ =>
        T.σ.omega (γ θ) (Fr₀.frame θ u) ((J a).endo (γ θ) (Fr₀.frame θ v))) U := fun a =>
      (hA_sm.clm_apply ((hJa_sm a).clm_apply hΦv)).congr fun θ hθ => heq_chart a θ hθ
    have hJ0_c : ContinuousOn (fun z : Λ × ℝ =>
        acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, φ (γ z.2))) (univ ×ˢ U) :=
      (hJcont0 x₀).comp (f := fun z : Λ × ℝ => (z.1, φ (γ z.2)))
        (continuousOn_fst.prod (hγφ.continuousOn.comp continuousOn_snd fun _ hz => hz.2))
        fun z hz => ⟨mem_univ _, φ.map_source hz.2⟩
    have hΦvc : ContinuousOn (fun z : Λ × ℝ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v)) (univ ×ˢ U) :=
      hΦv.continuousOn.comp continuousOn_snd fun _ hz => hz.2
    have hAc : ContinuousOn (fun z : Λ × ℝ => A_fun z.2) (univ ×ˢ U) :=
      hA_sm.continuousOn.comp continuousOn_snd fun _ hz => hz.2
    have h0_c : ContinuousOn (fun z : Λ × ℝ =>
        T.σ.omega (γ z.2) (Fr₀.frame z.2 u) ((J z.1).endo (γ z.2) (Fr₀.frame z.2 v))) (univ ×ˢ U) :=
      (hAc.clm_apply (hJ0_c.clm_apply hΦvc)).congr fun z hz => heq_chart z.1 z.2 hz.2
    have hAd_c : ContinuousOn (deriv A_fun) U :=
      (hA_sm.deriv_of_isOpen hUo (m := 0) (by exact_mod_cast (le_top : (0 : ℕ∞) + 1 ≤ ⊤))).continuousOn
    have hΦvd_c : ContinuousOn (deriv (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v))) U :=
      (hΦv.deriv_of_isOpen hUo (m := 0) (by exact_mod_cast (le_top : (0 : ℕ∞) + 1 ≤ ⊤))).continuousOn
    have hγφd_c : ContinuousOn (deriv (fun θ => φ (γ θ))) U :=
      (hγφ.deriv_of_isOpen hUo (m := 0) (by exact_mod_cast (le_top : (0 : ℕ∞) + 1 ≤ ⊤))).continuousOn
    have hJd_c : ContinuousOn (fun z : Λ × ℝ =>
        fderiv ℝ (fun y => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y)) (φ (γ z.2))
          (deriv (fun θ => φ (γ θ)) z.2)) (univ ×ˢ U) :=
      ((hJcont1 x₀).comp (f := fun z : Λ × ℝ => (z.1, φ (γ z.2)))
        (continuousOn_fst.prod (hγφ.continuousOn.comp continuousOn_snd fun _ hz => hz.2))
        fun z hz => ⟨mem_univ _, φ.map_source hz.2⟩).clm_apply
        (hγφd_c.comp continuousOn_snd fun _ hz => hz.2)
    have h1_c : ContinuousOn (fun z : Λ × ℝ =>
        deriv (fun θ : ℝ =>
          T.σ.omega (γ θ) (Fr₀.frame θ u) ((J z.1).endo (γ θ) (Fr₀.frame θ v))) z.2) (univ ×ˢ U) := by
      let D : Λ × ℝ → ℝ := fun z =>
        deriv A_fun z.2 (acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, φ (γ z.2))
          (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v))) +
        A_fun z.2 ((fderiv ℝ (fun y => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y))
          (φ (γ z.2)) (deriv (fun θ => φ (γ θ)) z.2))
          (mfderiv T.I 𝓘(ℝ, T.E) φ (γ z.2) (Fr₀.frame z.2 v)) +
          acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, φ (γ z.2))
            (deriv (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v)) z.2))
      have hAdc : ContinuousOn (fun z : Λ × ℝ => deriv A_fun z.2) (univ ×ˢ U) :=
        hAd_c.comp continuousOn_snd fun _ hz => hz.2
      have hΦvdc : ContinuousOn (fun z : Λ × ℝ =>
          deriv (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v)) z.2) (univ ×ˢ U) :=
        hΦvd_c.comp continuousOn_snd fun _ hz => hz.2
      have hDc : ContinuousOn D (univ ×ˢ U) :=
        (hAdc.clm_apply (hJ0_c.clm_apply hΦvc)).add
          (hAc.clm_apply ((hJd_c.clm_apply hΦvc).add (hJ0_c.clm_apply hΦvdc)))
      refine hDc.congr fun z hz => ?_
      have hev : (fun θ => T.σ.omega (γ θ) (Fr₀.frame θ u) ((J z.1).endo (γ θ) (Fr₀.frame θ v))) =ᶠ[𝓝 z.2]
          fun θ => A_fun θ (acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, φ (γ θ))
            (mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v))) := by
        filter_upwards [hUo.mem_nhds hz.2] with θ hθ
        exact heq_chart z.1 θ hθ
      rw [hev.deriv_eq]
      have hdA : HasDerivAt A_fun (deriv A_fun z.2) z.2 :=
        ((hA_sm.contDiffAt (hUo.mem_nhds hz.2)).differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasDerivAt
      have hdΦv : HasDerivAt (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v))
          (deriv (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ v)) z.2) z.2 :=
        ((hΦv.contDiffAt (hUo.mem_nhds hz.2)).differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasDerivAt
      have hdγφ : HasDerivAt (fun θ => φ (γ θ)) (deriv (fun θ => φ (γ θ)) z.2) z.2 :=
        ((hγφ.contDiffAt (hUo.mem_nhds hz.2)).differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasDerivAt
      have hdJ_f : HasFDerivAt (fun y => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y))
          (fderiv ℝ (fun y => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y)) (φ (γ z.2)))
          (φ (γ z.2)) :=
        (((hJslice z.1 x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hz.2))).differentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hdJ : HasDerivAt (fun θ => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, φ (γ θ)))
          (fderiv ℝ (fun y => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y)) (φ (γ z.2))
            (deriv (fun θ => φ (γ θ)) z.2)) z.2 := by
        simpa only [Function.comp_def] using hdJ_f.comp_hasDerivAt z.2 hdγφ
      have htot := hdA.clm_apply (hdJ.clm_apply hdΦv)
      simpa [D] using htot.deriv
    exact ⟨U, hUo, hθ₀U, hslice_sm, h0_c, h1_c⟩
  refine ⟨fun a => contDiff_iff_contDiffAt.2 fun θ₀ => ?_,
    continuous_iff_continuousAt.2 fun ⟨a₀, θ₀⟩ => ?_,
    continuous_iff_continuousAt.2 fun ⟨a₀, θ₀⟩ => ?_⟩
  · obtain ⟨U, hUo, hθ₀U, hsm, _, _⟩ := hloc θ₀
    exact (hsm a).contDiffAt (hUo.mem_nhds hθ₀U)
  · obtain ⟨U, hUo, hθ₀U, _, h0c, _⟩ := hloc θ₀
    exact h0c.continuousAt ((isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hθ₀U⟩)
  · obtain ⟨U, hUo, hθ₀U, _, _, h1c⟩ := hloc θ₀
    exact h1c.continuousAt ((isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hθ₀U⟩)

private theorem invSqrt_family_props {Λ : Type} [TopologicalSpace Λ]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (M : Λ × ℝ → V →L[ℝ] V)
    (hMsym : ∀ a θ u v, ⟪M (a, θ) u, v⟫ = ⟪u, M (a, θ) v⟫)
    (hMpos : ∀ a θ u, u ≠ 0 → 0 < ⟪M (a, θ) u, u⟫)
    (hM_slice_sm : ∀ a : Λ, ContDiff ℝ ∞ (fun θ => M (a, θ)))
    (hM_cont : Continuous M)
    (hMd_cont : Continuous (fun z : Λ × ℝ => deriv (fun θ => M (z.1, θ)) z.2)) :
    let B : Λ × ℝ → V →L[ℝ] V := fun z => invSqrt (M z)
    (∀ a, ContDiff ℝ ∞ (fun θ => B (a, θ))) ∧
    Continuous B ∧
    Continuous (fun z : Λ × ℝ => deriv (fun θ => B (z.1, θ)) z.2) ∧
    (∀ a, ContDiff ℝ ∞ (fun θ => (B (a, θ)).inverse)) ∧
    Continuous (fun z : Λ × ℝ => (B z).inverse) ∧
    Continuous (fun z : Λ × ℝ => deriv (fun θ => (B (z.1, θ)).inverse) z.2) := by
  intro B
  have hinvSqrt_at : ∀ P : V →L[ℝ] V, IsUnit (qMap P) →
      ContDiffAt ℝ ∞ (invSqrt : (V →L[ℝ] V) → (V →L[ℝ] V)) P := fun P hP => by
    obtain ⟨u, hu⟩ := hP
    have h1 : ContDiffAt ℝ ∞
        (Ring.inverse : C(ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, V →L[ℝ] V) →
          C(ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, V →L[ℝ] V)) (qMap P) := by
      rw [← hu]
      exact contDiffAt_ring_inverse ℝ
        (R := C(ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle, V →L[ℝ] V)) u
    have h2 : ContDiffAt ℝ ∞ (fun Q : V →L[ℝ] V => Ring.inverse (qMap Q)) P :=
      h1.comp P (contDiff_qMap (E := V)).contDiffAt
    exact ((integ (E := V)).contDiff.contDiffAt.comp P h2).const_smul (2 / π)
  have hB_slice_sm : ∀ a : Λ, ContDiff ℝ ∞ (fun θ => B (a, θ)) := fun a => by
    rw [← contDiffOn_univ]
    exact contDiffOn_invSqrt (hM_slice_sm a).contDiffOn fun θ _ => isUnit_qMap_of_pos2 (hMpos a θ)
  have hB_cont : Continuous B :=
    continuous_iff_continuousAt.2 fun z =>
      (hinvSqrt_at (M z) (isUnit_qMap_of_pos2 (hMpos z.1 z.2))).continuousAt.comp hM_cont.continuousAt
  have hBd_cont : Continuous (fun z : Λ × ℝ => deriv (fun θ => B (z.1, θ)) z.2) := by
    have h1 : Continuous (fun z : Λ × ℝ => fderiv ℝ invSqrt (M z) (deriv (fun θ => M (z.1, θ)) z.2)) := by
      have hfd_c : Continuous (fun z : Λ × ℝ => fderiv ℝ (invSqrt : (V →L[ℝ] V) → (V →L[ℝ] V)) (M z)) :=
        continuous_iff_continuousAt.2 fun z =>
          (((hinvSqrt_at (M z) (isUnit_qMap_of_pos2 (hMpos z.1 z.2))).fderiv_right (m := 0)
            (by exact_mod_cast (le_top : (0 : ℕ∞) + 1 ≤ ⊤))).continuousAt).comp hM_cont.continuousAt
      exact hfd_c.clm_apply hMd_cont
    have heq : (fun z : Λ × ℝ => deriv (fun θ => B (z.1, θ)) z.2) =
        fun z => fderiv ℝ invSqrt (M z) (deriv (fun θ => M (z.1, θ)) z.2) := by
      funext ⟨a, θ⟩
      have hd1 : HasFDerivAt (invSqrt : (V →L[ℝ] V) → (V →L[ℝ] V)) (fderiv ℝ invSqrt (M (a, θ))) (M (a, θ)) :=
        ((hinvSqrt_at (M (a, θ)) (isUnit_qMap_of_pos2 (hMpos a θ))).differentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd2 : HasDerivAt (fun r => M (a, r)) (deriv (fun r => M (a, r)) θ) θ :=
        ((hM_slice_sm a).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt
      exact (hd1.comp_hasDerivAt θ hd2).deriv
    rw [heq]; exact h1
  have hB_invble : ∀ z, (B z).IsInvertible := fun z =>
    ⟨(LinearEquiv.ofBijective (B z).toLinearMap (invSqrt_pos_props2 (hMsym z.1 z.2) (hMpos z.1 z.2)).2).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have hBinv_cont : Continuous (fun z : Λ × ℝ => (B z).inverse) :=
    continuous_iff_continuousAt.2 fun z =>
      ((hB_invble z).contDiffAt_map_inverse (n := ∞)).continuousAt.comp hB_cont.continuousAt
  have hBinv_slice_sm : ∀ a : Λ, ContDiff ℝ ∞ (fun θ => (B (a, θ)).inverse) := fun a =>
    contDiff_iff_contDiffAt.2 fun θ =>
      ContDiffAt.comp (g := (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V))) θ
        ((hB_invble (a, θ)).contDiffAt_map_inverse (n := ∞)) (hB_slice_sm a).contDiffAt
  have hBinvd_cont : Continuous (fun z : Λ × ℝ => deriv (fun θ => (B (z.1, θ)).inverse) z.2) := by
    have h1 : Continuous (fun z : Λ × ℝ => fderiv ℝ ContinuousLinearMap.inverse (B z)
        (deriv (fun θ => B (z.1, θ)) z.2)) := by
      have hfd_c : Continuous (fun z : Λ × ℝ =>
          fderiv ℝ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (B z)) :=
        continuous_iff_continuousAt.2 fun z =>
          ((((hB_invble z).contDiffAt_map_inverse (n := ∞)).fderiv_right (m := 0)
            (by exact_mod_cast (le_top : (0 : ℕ∞) + 1 ≤ ⊤))).continuousAt).comp hB_cont.continuousAt
      exact hfd_c.clm_apply hBd_cont
    have heq : (fun z : Λ × ℝ => deriv (fun θ => (B (z.1, θ)).inverse) z.2) =
        fun z => fderiv ℝ ContinuousLinearMap.inverse (B z) (deriv (fun θ => B (z.1, θ)) z.2) := by
      funext ⟨a, θ⟩
      have hd1 : HasFDerivAt (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V))
          (fderiv ℝ ContinuousLinearMap.inverse (B (a, θ))) (B (a, θ)) :=
        (((hB_invble (a, θ)).contDiffAt_map_inverse (n := ∞)).differentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
      have hd2 : HasDerivAt (fun r => B (a, r)) (deriv (fun r => B (a, r)) θ) θ :=
        ((hB_slice_sm a).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt
      exact (hd1.comp_hasDerivAt θ hd2).deriv
    rw [heq]; exact h1
  exact ⟨hB_slice_sm, hB_cont, hBd_cont, hBinv_slice_sm, hBinv_cont, hBinvd_cont⟩

set_option maxHeartbeats 800000 in
/-- Uniform spectral gap over a compact space `Λ` for a family of `σ`-compatible almost complex
structures whose chart matrices are slicewise `C^∞` and jointly `C^1`-continuous in space. -/
theorem exists_uniform_end_gap_compact {Λ : Type} [TopologicalSpace Λ] [CompactSpace Λ] [Nonempty Λ]
    (p : FloerEnd T) (J : Λ → AlmostComplexStructure T.I T.M)
    (hJcompat : ∀ a, T.σ.IsCompatibleWith (J a))
    (hJslice : ∀ (a : Λ) (x₀ : T.M),
      ContDiffOn ℝ ∞ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J a) x₀ (0, y))
        (extChartAt T.I x₀).target)
    (hJcont0 : ∀ x₀ : T.M, ContinuousOn
      (fun z : Λ × T.E => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, z.2))
      (univ ×ˢ (extChartAt T.I x₀).target))
    (hJcont1 : ∀ x₀ : T.M, ContinuousOn
      (fun z : Λ × T.E => fderiv ℝ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J z.1) x₀ (0, y)) z.2)
      (univ ×ˢ (extChartAt T.I x₀).target)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ a : Λ, p.avoids (J a) δ₀ := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : SecondCountableTopology T.M := by
    haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
    haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M
  set n := Module.finrank ℝ T.E
  let V := EuclideanSpace ℝ (Fin n)
  by_cases hnt : Nontrivial V
  · haveI : Nontrivial V := hnt
    obtain ⟨a_init⟩ := ‹Nonempty Λ›
    obtain ⟨G⟩ := exists_germ T p
    obtain ⟨Fr₀, hFr₀⟩ := exists_frame T p (J a_init) (hJcompat a_init) G
    let γ : ℝ → T.M := fun θ => p.loop (θ : FloerTime)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let M : Λ × ℝ → V →L[ℝ] V := fun z =>
      LinearMap.toContinuousLinearMap
        { toFun := fun u => ∑ i : Fin n,
            (T.σ.omega (γ z.2) (Fr₀.frame z.2 u) ((J z.1).endo (γ z.2) (Fr₀.frame z.2 (e i)))) • e i
          map_add' := fun u₁ u₂ => by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
              RingHom.id_apply, Finset.smul_sum] }
    have hM_inner : ∀ (a : Λ) (θ : ℝ) (u v : V),
        ⟪M (a, θ) u, v⟫ = T.σ.omega (γ θ) (Fr₀.frame θ u) ((J a).endo (γ θ) (Fr₀.frame θ v)) := by
      intro a θ u v
      have hv : v = ∑ i : Fin n, ⟪e i, v⟫ • e i := by
        conv_lhs => rw [← e.sum_repr v]
        refine Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply, real_inner_comm]
      change ⟪∑ i : Fin n,
          (T.σ.omega (γ θ) (Fr₀.frame θ u) ((J a).endo (γ θ) (Fr₀.frame θ (e i)))) • e i, v⟫ = _
      rw [sum_inner]; simp_rw [real_inner_smul_left]
      conv_rhs => rw [hv]
      simp only [map_sum, _root_.map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hMsym : ∀ (a : Λ) (θ : ℝ) (u v : V), ⟪M (a, θ) u, v⟫ = ⟪u, M (a, θ) v⟫ := fun a θ u v => by
      rw [hM_inner, real_inner_comm, hM_inner, compat_metric_symm' (hJcompat a)]
    have hMpos : ∀ (a : Λ) (θ : ℝ) (u : V), u ≠ 0 → 0 < ⟪M (a, θ) u, u⟫ := fun a θ u hu => by
      rw [hM_inner]
      exact (hJcompat a).1 (γ θ) (Fr₀.frame θ u) fun h0 =>
        hu ((Fr₀.frame θ).injective (h0.trans (map_zero _).symm))
    have hFr₀_per : ∀ (θ : ℝ) (v : V), (Fr₀.frame (θ + 1) v : T.E) = Fr₀.frame θ v := fun θ v =>
      congrArg (fun z : TangentBundle T.I T.M => (show T.E from z.2)) (Fr₀.framePeriodic θ v)
    have hγ_per : ∀ θ : ℝ, γ (θ + 1) = γ θ := fun θ => Fr₀.periodic θ
    have hM_per : ∀ a θ, M (a, θ + 1) = M (a, θ) := fun a θ => by
      apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
      rw [hM_inner, hM_inner, hγ_per θ, hFr₀_per θ u, hFr₀_per θ v]
    have hMeq : M = fun z => ∑ j : Fin n,
        ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j)) (M z (e j)) := by
      funext z; apply ContinuousLinearMap.ext; intro u
      rw [ContinuousLinearMap.sum_apply]
      have hu : u = ∑ j : Fin n, ⟪e j, u⟫ • e j := by
        conv_lhs => rw [← e.sum_repr u]
        refine Finset.sum_congr rfl fun j _ => by rw [e.repr_apply_apply, real_inner_comm]
      conv_lhs => rw [hu, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul]; rfl
    have hcoeff_props := fun u v => coeff_smooth_cont_deriv p J Fr₀ hJslice hJcont0 hJcont1 u v
    have hM_slice_sm : ∀ a : Λ, ContDiff ℝ ∞ (fun θ => M (a, θ)) := fun a => by
      have h1 : (fun θ => M (a, θ)) = fun θ => ∑ j : Fin n,
          ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))
            (∑ i : Fin n, (T.σ.omega (γ θ) (Fr₀.frame θ (e j))
              ((J a).endo (γ θ) (Fr₀.frame θ (e i)))) • e i) := by
        funext θ; exact congrFun hMeq (a, θ)
      rw [h1]
      exact ContDiff.sum fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))).contDiff.comp
          (ContDiff.sum fun i _ => ((hcoeff_props (e j) (e i)).1 a).smul contDiff_const)
    have hM_cont : Continuous M := by
      have h1 : M = fun z => ∑ j : Fin n,
          ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))
            (∑ i : Fin n, (T.σ.omega (γ z.2) (Fr₀.frame z.2 (e j))
              ((J z.1).endo (γ z.2) (Fr₀.frame z.2 (e i)))) • e i) := by
        funext z; exact congrFun hMeq z
      rw [h1]
      exact continuous_finset_sum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))).continuous.comp
          (continuous_finset_sum _ fun i _ => ((hcoeff_props (e j) (e i)).2.1).smul continuous_const)
    have hMd_cont : Continuous (fun z : Λ × ℝ => deriv (fun θ => M (z.1, θ)) z.2) := by
      let D : Λ × ℝ → V →L[ℝ] V := fun z => ∑ j : Fin n,
        ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))
          (∑ i : Fin n, deriv (fun θ => T.σ.omega (γ θ) (Fr₀.frame θ (e j))
            ((J z.1).endo (γ θ) (Fr₀.frame θ (e i)))) z.2 • e i)
      have hDc : Continuous D := continuous_finset_sum _ fun j _ =>
        (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))).continuous.comp
          (continuous_finset_sum _ fun i _ => ((hcoeff_props (e j) (e i)).2.2).smul continuous_const)
      have heq : (fun z : Λ × ℝ => deriv (fun θ => M (z.1, θ)) z.2) = D := by
        funext ⟨a, θ⟩
        have hM_fun : (fun r => M (a, r)) = fun r => ∑ j : Fin n,
            ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))
              (∑ i : Fin n, (T.σ.omega (γ r) (Fr₀.frame r (e j))
                ((J a).endo (γ r) (Fr₀.frame r (e i)))) • e i) := by
          funext r; exact congrFun hMeq (a, r)
        rw [hM_fun]
        have hhd : HasDerivAt (fun r => ∑ j : Fin n,
            ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))
              (∑ i : Fin n, (T.σ.omega (γ r) (Fr₀.frame r (e j))
                ((J a).endo (γ r) (Fr₀.frame r (e i)))) • e i)) (D (a, θ)) θ := by
          refine HasDerivAt.sum fun j _ => ?_
          refine (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (e j))).hasFDerivAt.comp_hasDerivAt θ ?_
          refine HasDerivAt.sum fun i _ => ?_
          exact (((hcoeff_props (e j) (e i)).1 a).differentiable
            (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt.smul_const (e i)
        exact hhd.deriv
      rw [heq]; exact hDc
    obtain ⟨hB_slice_sm, hB_cont, _, hBinv_slice_sm, hBinv_cont, hBinvd_cont⟩ :=
      invSqrt_family_props M hMsym hMpos hM_slice_sm hM_cont hMd_cont
    let B : Λ × ℝ → V →L[ℝ] V := fun z => invSqrt (M z)
    have hB_props : ∀ a θ,
        (∀ u v, ⟪M (a, θ) (B (a, θ) u), B (a, θ) v⟫ = ⟪u, v⟫) ∧ Function.Bijective (B (a, θ)) :=
      fun a θ => invSqrt_pos_props2 (hMsym a θ) (hMpos a θ)
    have hB_per : ∀ a θ, B (a, θ + 1) = B (a, θ) := fun a θ => by
      change invSqrt (M (a, θ + 1)) = invSqrt (M (a, θ)); rw [hM_per a θ]
    let Beq : Λ → ℝ → (V ≃L[ℝ] V) := fun a θ =>
      (LinearEquiv.ofBijective (B (a, θ)).toLinearMap (hB_props a θ).2).toContinuousLinearEquiv
    let Binv : Λ × ℝ → V →L[ℝ] V := fun z => (B z).inverse
    have hBinv_eq : ∀ a θ, Binv (a, θ) = (Beq a θ).symm.toContinuousLinearMap := fun a θ => by
      have heq : (Beq a θ : V →L[ℝ] V) = B (a, θ) := by ext v; rfl
      change (B (a, θ)).inverse = (Beq a θ).symm.toContinuousLinearMap
      rw [← heq, ContinuousLinearMap.inverse_equiv]
    let Fr : ∀ a : Λ, p.Frame (J a) n := fun a =>
      { compatible := hJcompat a
        periodic := Fr₀.periodic
        hSmooth := Fr₀.hSmooth
        hPeriodic := Fr₀.hPeriodic
        frame := fun θ => (Beq a θ).trans (Fr₀.frame θ)
        framePeriodic := fun θ v => by
          have h1 : B (a, θ + 1) v = B (a, θ) v := congrArg (fun L : V →L[ℝ] V => L v) (hB_per a θ)
          change (⟨γ (θ + 1), Fr₀.frame (θ + 1) (B (a, θ + 1) v)⟩ : TangentBundle T.I T.M) =
            ⟨γ θ, Fr₀.frame θ (B (a, θ) v)⟩
          rw [h1]; exact Fr₀.framePeriodic θ (B (a, θ) v)
        frameSmooth := fun v θ₀ => by
          have hBt : ContDiff ℝ ∞ (fun θ => B (a, θ) v) :=
            (hB_slice_sm a).clm_apply contDiff_const
          have hsum : ∀ θ, Fr₀.frame θ (B (a, θ) v) =
              ∑ i : Fin n, ⟪e i, B (a, θ) v⟫ • Fr₀.frame θ (e i) := fun θ => by
            have h1 : B (a, θ) v = ∑ i : Fin n, ⟪e i, B (a, θ) v⟫ • e i := by
              conv_lhs => rw [← e.sum_repr (B (a, θ) v)]
              refine Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply, real_inner_comm]
            conv_lhs => rw [h1, map_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul]
          set x₀ := γ θ₀
          set φ := extChartAt T.I x₀
          rw [Bundle.contMDiffAt_totalSpace]
          refine ⟨p.smooth θ₀, ?_⟩
          have hsrc : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ φ.source :=
            (p.smooth.continuous.continuousAt (x := θ₀)).preimage_mem_nhds
              ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
          have hΦ : ∀ i : Fin n, ContDiffAt ℝ ∞
              (fun θ => mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (e i))) θ₀ := fun i =>
            smooth_coord T.I γ (fun θ => Fr₀.frame θ (e i)) θ₀ (Fr₀.frameSmooth (e i) θ₀)
          have hcoord : ContDiffAt ℝ ∞ (fun θ =>
              ∑ i : Fin n, ⟪e i, B (a, θ) v⟫ •
                mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (e i))) θ₀ :=
            ContDiffAt.sum fun i _ =>
              (((innerSL ℝ (e i)).contDiff.comp hBt).contDiffAt).smul (hΦ i)
          refine hcoord.contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hsrc] with θ hθ
          rw [triv_snd T.I x₀ hθ]
          change mfderiv T.I 𝓘(ℝ, T.E) φ (γ θ) (Fr₀.frame θ (B (a, θ) v)) = _
          rw [hsum θ, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul]
        metric := fun θ u w => by
          change ⟪u, w⟫ = T.σ.omega (γ θ) (Fr₀.frame θ (B (a, θ) u))
            ((J a).endo (γ θ) (Fr₀.frame θ (B (a, θ) w)))
          rw [← hM_inner a θ, (hB_props a θ).1]
        flow := Fr₀.flow, region := Fr₀.region, opened := Fr₀.opened,
        along := Fr₀.along, smooth := Fr₀.smooth, start := Fr₀.start,
        trajectory := Fr₀.trajectory, ode := Fr₀.ode, segment := Fr₀.segment }
    have hFr_nd : ∀ a, (Fr a).nonDegenerate := fun a v hv => by
      have h01 : ((Fr a).frame 1 v : T.E) = ((Fr a).frame 0 v : T.E) := by
        have h := congrArg (fun z : TangentBundle T.I T.M => (show T.E from z.2))
          ((Fr a).framePeriodic 0 v)
        rw [zero_add] at h; exact h
      have h2 := congrArg ((Fr a).frame 1) hv
      change (Fr a).frame 1 (((Fr a).frame 1).symm
        (mfderiv T.I T.I (Fr₀.flow 1) (p.loop ((0 : ℝ) : FloerTime)) ((Fr a).frame 0 v))) =
        (Fr a).frame 1 v at h2
      rw [((Fr a).frame 1).apply_symm_apply, hFr₀] at h2
      have h3 := G.nondeg ((Fr a).frame 0 v) (h2.trans h01)
      exact ((Fr a).frame 0).injective (h3.trans (map_zero _).symm)
    have hP₀_bij : ∀ θ, Function.Bijective (Fr₀.transport θ) :=
      transportBijective T.I T.boundaryless Fr₀
    have hP₀_sm : ContDiff ℝ ∞ (fun θ => Fr₀.transport θ) :=
      (geometryCoefficients T.I T.boundaryless Fr₀ hP₀_bij).1
    let P₀eq : ℝ → (V ≃L[ℝ] V) := fun θ =>
      (LinearEquiv.ofBijective (Fr₀.transport θ).toLinearMap (hP₀_bij θ)).toContinuousLinearEquiv
    let P₀inv : ℝ → V →L[ℝ] V := fun θ => (P₀eq θ).symm.toContinuousLinearMap
    have hP₀inv_cont : Continuous P₀inv := by
      have heq : P₀inv = fun θ => (Fr₀.transport θ).inverse := funext fun θ => by
        have h1 : (P₀eq θ : V →L[ℝ] V) = Fr₀.transport θ := by ext v; rfl
        change (P₀eq θ).symm.toContinuousLinearMap = (Fr₀.transport θ).inverse
        rw [← h1, ContinuousLinearMap.inverse_equiv]
      rw [heq]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      have h1 : ContinuousAt (ContinuousLinearMap.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (Fr₀.transport θ) := by
        have heq0 : (P₀eq θ : V →L[ℝ] V) = Fr₀.transport θ := by ext v; rfl
        rw [← heq0]; exact (contDiffAt_map_inverse (n := ∞) (P₀eq θ)).continuousAt
      exact h1.comp hP₀_sm.continuous.continuousAt
    let C : Λ × ℝ → V →L[ℝ] V := fun z =>
      ((Fr z.1).frame z.2).symm.toContinuousLinearMap.comp
        ((endoCLM' (T := T) (J z.1) (γ z.2)).comp ((Fr z.1).frame z.2).toContinuousLinearMap)
    have hC_apply : ∀ a θ v, C (a, θ) v = (Fr a).complex θ v := fun _ _ _ => rfl
    have hC_iso : ∀ a θ v, ‖C (a, θ) v‖ = ‖v‖ := fun a θ v => by
      have h1 : ⟪C (a, θ) v, C (a, θ) v⟫ = ⟪v, v⟫ := by
        rw [hC_apply]
        have hm := (Fr a).metric θ ((Fr a).complex θ v) ((Fr a).complex θ v)
        have h2 : (Fr a).frame θ ((Fr a).complex θ v) = (J a).endo (γ θ) ((Fr a).frame θ v) :=
          ((Fr a).frame θ).apply_symm_apply _
        rw [h2, (J a).sq, map_neg, T.σ.skew, neg_neg, ← (Fr a).metric θ v v] at hm
        exact hm
      have hsq : ‖C (a, θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1]
      nlinarith [norm_nonneg (C (a, θ) v), norm_nonneg v]
    have hC_cont : Continuous C := by
      let K₀ : ℝ → V →L[ℝ] V := fun θ =>
        (Fr₀.frame θ).symm.toContinuousLinearMap.comp
          (((J a_init).endo (γ θ)).comp (Fr₀.frame θ).toContinuousLinearMap)
      have hK₀_cont : Continuous K₀ := (geometryCoefficients T.I T.boundaryless Fr₀ hP₀_bij).2.1.continuous
      have hC₀_eq : ∀ (a : Λ) (θ : ℝ),
          (Fr₀.frame θ).symm.toContinuousLinearMap.comp
            ((endoCLM' (T := T) (J a) (γ θ)).comp (Fr₀.frame θ).toContinuousLinearMap) =
          (K₀ θ).comp (M (a, θ)) := fun a θ => by
        apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
        have hK₀f : ∀ w, Fr₀.frame θ (K₀ θ w) = (J a_init).endo (γ θ) (Fr₀.frame θ w) := fun w =>
          (Fr₀.frame θ).apply_symm_apply _
        have hK₀_skew : ∀ x y, ⟪K₀ θ x, y⟫ = -⟪K₀ θ y, x⟫ := fun x y => by
          rw [Fr₀.metric θ (K₀ θ x) y, Fr₀.metric θ (K₀ θ y) x, hK₀f x, hK₀f y,
            (hJcompat a_init).2, (hJcompat a_init).2, T.σ.skew]
        have h1 : ⟪((Fr₀.frame θ).symm.toContinuousLinearMap.comp
            ((endoCLM' (T := T) (J a) (γ θ)).comp (Fr₀.frame θ).toContinuousLinearMap)) u, v⟫ =
            T.σ.omega (γ θ) ((J a).endo (γ θ) (Fr₀.frame θ u)) ((J a_init).endo (γ θ) (Fr₀.frame θ v)) := by
          rw [Fr₀.metric θ _ v]
          change T.σ.omega (γ θ) (Fr₀.frame θ ((Fr₀.frame θ).symm ((J a).endo (γ θ) (Fr₀.frame θ u)))) _ = _
          rw [(Fr₀.frame θ).apply_symm_apply]
        rw [h1, ← hK₀f v, T.σ.skew, ← hM_inner a θ (K₀ θ v) u, hMsym a θ (K₀ θ v) u,
          hK₀_skew v (M (a, θ) u), neg_neg]
        rfl
      have hCeq : C = fun z => (Binv z).comp (((K₀ z.2).comp (M z)).comp (B z)) := by
        funext ⟨a, θ⟩; apply ContinuousLinearMap.ext; intro v
        rw [← hC₀_eq a θ, ContinuousLinearMap.comp_apply, hBinv_eq a θ]; rfl
      rw [hCeq]
      exact hBinv_cont.clm_comp (((hK₀_cont.comp continuous_snd).clm_comp hM_cont).clm_comp hB_cont)
    let Q : Λ × ℝ → V →L[ℝ] V := fun z => (Binv z).comp (Fr₀.transport z.2)
    have hQd_cont : Continuous (fun z : Λ × ℝ => deriv (fun θ => Q (z.1, θ)) z.2) := by
      have h1 : Continuous (fun z : Λ × ℝ =>
          (deriv (fun θ => Binv (z.1, θ)) z.2).comp (Fr₀.transport z.2) +
          (Binv z).comp (deriv (fun θ => Fr₀.transport θ) z.2)) :=
        (hBinvd_cont.clm_comp (hP₀_sm.continuous.comp continuous_snd)).add
          (hBinv_cont.clm_comp ((hP₀_sm.continuous_deriv (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).comp continuous_snd))
      have heq : (fun z : Λ × ℝ => deriv (fun θ => Q (z.1, θ)) z.2) =
          fun z => (deriv (fun θ => Binv (z.1, θ)) z.2).comp (Fr₀.transport z.2) +
            (Binv z).comp (deriv (fun θ => Fr₀.transport θ) z.2) := by
        funext ⟨a, θ⟩
        have hd1 : HasDerivAt (fun r => Binv (a, r)) (deriv (fun r => Binv (a, r)) θ) θ :=
          ((hBinv_slice_sm a).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt
        have hd2 : HasDerivAt (fun r => Fr₀.transport r) (deriv (fun r => Fr₀.transport r) θ) θ :=
          (hP₀_sm.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt
        have hcomp :=
          ((ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.hasFDerivAt
            (Binv (a, θ), Fr₀.transport θ)).comp_hasDerivAt θ (hd1.prod hd2)
        have hderiv := hcomp.deriv
        rw [IsBoundedBilinearMap.deriv_apply] at hderiv
        exact hderiv.trans (add_comm _ _)
      rw [heq]; exact h1
    let S : Λ × ℝ → V →L[ℝ] V := fun z =>
      (deriv (fun θ => Q (z.1, θ)) z.2).comp ((P₀inv z.2).comp (B z))
    have hS_cont : Continuous S := hQd_cont.clm_comp ((hP₀inv_cont.comp continuous_snd).clm_comp hB_cont)
    have hS_spec : ∀ a θ v, deriv (fun r => (Fr a).transport r v) θ = S (a, θ) ((Fr a).transport θ v) := by
      intro a θ v
      have hQ_sm : ContDiff ℝ ∞ (fun r => Q (a, r)) := (hBinv_slice_sm a).clm_comp hP₀_sm
      have h1 : HasDerivAt (fun r => Q (a, r)) (deriv (fun r => Q (a, r)) θ) θ :=
        (hQ_sm.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) θ).hasDerivAt
      have heq : (fun r => (Fr a).transport r v) = fun r => Q (a, r) (B (a, 0) v) := by
        funext r; change (Beq a r).symm _ = Binv (a, r) _; rw [hBinv_eq a r]; rfl
      rw [heq, (h1.clm_apply (hasDerivAt_const θ (B (a, 0) v))).deriv]
      simp only [map_zero, add_zero]
      change deriv (fun r => Q (a, r)) θ (B (a, 0) v) =
        deriv (fun r => Q (a, r)) θ (P₀inv θ (B (a, θ) ((Beq a θ).symm (Fr₀.transport θ (B (a, 0) v)))))
      congr 1
      have hBB : B (a, θ) ((Beq a θ).symm (Fr₀.transport θ (B (a, 0) v))) =
          Fr₀.transport θ (B (a, 0) v) := (Beq a θ).apply_symm_apply _
      rw [hBB]
      exact ((P₀eq θ).symm_apply_apply (B (a, 0) v)).symm
    have hcov : ∀ a₀ : Λ, ∃ W : Set Λ, IsOpen W ∧ a₀ ∈ W ∧
        ∃ g₀ > 0, g₀ < 1 ∧ ∀ a ∈ W, p.avoids (J a) g₀ := fun a₀ =>
      local_gap_of_continuous_CS_compact J rfl Fr hFr_nd C S hC_cont hS_cont hC_apply hC_iso hS_spec a₀
    choose W hWopen haW g₀ hg₀_pos hg₀_lt1 hg₀_av using hcov
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWopen fun a _ =>
      mem_iUnion.2 ⟨a, haW a⟩
    have hsne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := hs (mem_univ a_init)
      simp [hne] at this
    set δ₀ : ℝ := s.inf' hsne g₀
    refine ⟨δ₀, (Finset.lt_inf'_iff hsne).2 fun a _ => hg₀_pos a, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hsne
      exact (Finset.inf'_le g₀ ha).trans_lt (hg₀_lt1 a)
    · intro a
      obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 (hs (mem_univ a))
      intro n' G' u val hu hgraph
      exact (Finset.inf'_le g₀ hi).trans_lt (hg₀_av i a hai n' G' u val hu hgraph)
  · haveI := not_nontrivial_iff_subsingleton.1 hnt
    refine ⟨1 / 2, by norm_num, by norm_num, fun _ n' G' u _ hu _ => ?_⟩
    have hn' : n' = n := by
      have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n')) = Module.finrank ℝ T.E :=
        (G'.frame 0).toLinearEquiv.finrank_eq
      rwa [finrank_euclideanSpace_fin] at h
    subst hn'
    exact absurd (Lp.ext (Eventually.of_forall fun _ => Subsingleton.elim _ _)) hu

end UniformGap

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
