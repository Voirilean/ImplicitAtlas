import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.LiftAndHolo
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Cylinder

/-!
# Two-Sided Energy Comparison for the Symplectic Graph Target

Proves `holomorphic_and_energy` for `FloerGraphTarget`:
- On bubble branches (`c ≠ a.tree.main i`), exact equality `floerEnergyOn = localEnergy J_big`.
- On main branches (`c = a.tree.main i`), pointwise energy density comparison using `liftC` and
  change of variables along `(t, s) = coordMap a₀ z` with Jacobian determinant `|det| = dt² + ds²`,
  plus the `T²`-area bound `(2ε)²`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000

open scoped Classical Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

section Constants

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Lower energy comparison constant `C_lower = 4`. -/
def C_lower : ℝ := 4

theorem C_lower_pos : (0 : ℝ) < C_lower := by unfold C_lower; norm_num

/-- Upper energy comparison constant `C_upper = max 3 (weightK σ + 4 * couplingC0 σ)`. -/
def C_upper (σ : AN.FloerHamiltonianSimplex M.symp n) : ℝ :=
  max 3 (weightK σ + 4 * couplingC0 σ)

theorem C_upper_pos (σ : AN.FloerHamiltonianSimplex M.symp n) : 0 < C_upper σ :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

end Constants

section Helpers

private lemma sigmaFinite_volume_real : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨⟨fun n => Set.Icc (-(n : ℝ)) n,
    fun _ => Set.mem_univ _,
    fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨Nat.ceil |x|, by
      have h1 : |x| ≤ Nat.ceil |x| := Nat.le_ceil |x|
      exact ⟨by linarith [neg_le_abs x], le_trans (le_abs_self x) h1⟩⟩⟩⟩⟩

private lemma sigmaFinite_volume_complex : SigmaFinite (volume : Measure ℂ) :=
  ⟨⟨⟨fun n => Metric.closedBall (0 : ℂ) n,
    fun _ => Set.mem_univ _,
    fun n => (isCompact_closedBall (0 : ℂ) n).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun z => ⟨Nat.ceil ‖z‖, by
      simp [Metric.mem_closedBall, dist_zero_right, Nat.le_ceil]⟩⟩⟩⟩

private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  haveI : SigmaFinite (volume : Measure ℂ) := sigmaFinite_volume_complex
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

private lemma volume_singleton_prod_univ :
    volume ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0 := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_Ioo_prod_Ioo (a b c d : ℝ) :
    volume (Ioo a b ×ˢ Ioo c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

private lemma isOpen_angleCircle_ne_zero :
    IsOpen {t : AN.AngleCircle | t ≠ (0 : AN.AngleCircle)} := by
  rw [Metric.isOpen_iff]
  intro t ht
  refine ⟨dist t 0, dist_pos.mpr ht, fun s hs h0 => ?_⟩
  rw [Metric.mem_ball, h0, dist_comm] at hs
  exact lt_irrefl _ hs

private lemma angleCircle_norm_coe_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(x : AN.AngleCircle)‖ = |x| := by
  rw [QuotientAddGroup.norm_mk]
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (AddSubgroup.zero_mem _)).trans ?_
    simp [Real.dist_eq]
  · haveI : Nonempty (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
      ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun ⟨y, hy⟩ => ?_
    rcases hy with ⟨k, hk⟩
    dsimp only at hk ⊢
    rw [← hk, zsmul_eq_mul, Real.dist_eq]
    have hpi := Real.pi_pos
    have hx1 : -Real.pi ≤ x := (abs_le.mp hx).1
    have hx2 : x ≤ Real.pi := (abs_le.mp hx).2
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
      · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
        have hdiff : Real.pi ≤ x - (k : ℝ) * (2 * Real.pi) := by nlinarith
        have habs : |x - (k : ℝ) * (2 * Real.pi)| = x - (k : ℝ) * (2 * Real.pi) :=
          abs_of_nonneg (by linarith)
        rw [habs]
        linarith
      · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkpos
        have hdiff : x - (k : ℝ) * (2 * Real.pi) ≤ -Real.pi := by nlinarith
        have habs : |x - (k : ℝ) * (2 * Real.pi)| = -(x - (k : ℝ) * (2 * Real.pi)) :=
          abs_of_nonpos (by linarith)
        rw [habs]
        linarith

private lemma angleCircle_dist_sub_pi (t₀ : ℝ) :
    dist ((t₀ - Real.pi : ℝ) : AN.AngleCircle) ((t₀ : ℝ) : AN.AngleCircle) = Real.pi := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, sub_sub_cancel_left,
    QuotientAddGroup.mk_neg, norm_neg,
    angleCircle_norm_coe_eq_abs (by rw [abs_of_pos Real.pi_pos])]
  exact abs_of_pos Real.pi_pos

private lemma angleCircle_dist_zero_neg_pi :
    dist ((0 : ℝ) : AN.AngleCircle) ((-Real.pi : ℝ) : AN.AngleCircle) = Real.pi := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, zero_sub, neg_neg,
    angleCircle_norm_coe_eq_abs (by rw [abs_of_pos Real.pi_pos])]
  exact abs_of_pos Real.pi_pos

private lemma aemeasurable_normSq_deriv_div {U U₁ : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hU₁ : IsOpen U₁) (hsub : U₁ ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U₁, f z ≠ 0) :
    AEMeasurable (fun z => ENNReal.ofReal (Complex.normSq (deriv f z / f z)))
      (volume.restrict U₁) := by
  let u_ext : ℂ → ℝ := Set.indicator U (fun z => (f z).re)
  let v_ext : ℂ → ℝ := Set.indicator U (fun z => (f z).im)
  have hmeas_ind : ∀ g : ℂ → ℝ, ContinuousOn g U → Measurable (Set.indicator U g) := by
    intro g hg
    refine measurable_of_isOpen fun V hV => ?_
    have hpre : Set.indicator U g ⁻¹' V =
        (U ∩ g ⁻¹' V) ∪ (Uᶜ ∩ if (0 : ℝ) ∈ V then Set.univ else ∅) := by
      ext z
      by_cases hz : z ∈ U
      · simp [Set.indicator_of_mem hz, hz]
      · by_cases h0 : (0 : ℝ) ∈ V <;> simp [Set.indicator_of_not_mem hz, hz, h0]
    rw [hpre]
    refine (hg.isOpen_inter_preimage hU hV).measurableSet.union (hU.measurableSet.compl.inter ?_)
    split_ifs <;> simp
  have hu_meas : Measurable u_ext :=
    hmeas_ind _ (Complex.continuous_re.comp_continuousOn hf.continuousOn)
  have hv_meas : Measurable v_ext :=
    hmeas_ind _ (Complex.continuous_im.comp_continuousOn hf.continuousOn)
  let c_seq : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ)⁻¹
  let du : ℕ → ℂ → ℝ := fun n z => (u_ext (z + c_seq n) - u_ext z) * ((n + 1 : ℕ) : ℝ)
  let dv : ℕ → ℂ → ℝ := fun n z => (v_ext (z + c_seq n) - v_ext z) * ((n + 1 : ℕ) : ℝ)
  have hdu_meas : ∀ n, AEMeasurable (du n) (volume.restrict U₁) := fun n =>
    (((hu_meas.comp (continuous_id.add continuous_const).measurable).sub hu_meas).mul
      measurable_const).aemeasurable
  have hdv_meas : ∀ n, AEMeasurable (dv n) (volume.restrict U₁) := fun n =>
    (((hv_meas.comp (continuous_id.add continuous_const).measurable).sub hv_meas).mul
      measurable_const).aemeasurable
  have hc_tendsto : Tendsto c_seq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ => ‖c_seq n‖) = fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ := by
      ext n; simp only [c_seq, norm_inv, Complex.norm_natCast]
    rw [hnorm]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht1_fn : ∀ z ∈ U₁,
      Tendsto (fun n => (c_seq n)⁻¹ • (f (z + c_seq n) - f z)) atTop (𝓝 (deriv f z)) ∧
      (∀ᶠ n in atTop, z + c_seq n ∈ U) := by
    intro z hz
    have hzU : z ∈ U := hsub hz
    have hf_diff : HasDerivAt f (deriv f z) z :=
      ((hf z hzU).differentiableAt (hU.mem_nhds hzU)).hasDerivAt
    have hsl : Tendsto (fun t : ℂ => t⁻¹ • (f (z + t) - f z)) (𝓝[≠] 0) (𝓝 (deriv f z)) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hf_diff
    have hc_nhds : Tendsto c_seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_tendsto
        (Filter.Eventually.of_forall fun n => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    refine ⟨hsl.comp hc_nhds, ?_⟩
    have hadd : Tendsto (fun n => z + c_seq n) atTop (𝓝 (z + 0)) :=
      tendsto_const_nhds.add hc_tendsto
    rw [add_zero] at hadd
    exact hadd.eventually (hU.mem_nhds hzU)
  have hre_aem : AEMeasurable (fun z => (deriv f z).re) (volume.restrict U₁) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop hdu_meas
      ((ae_restrict_iff' hU₁.measurableSet).mpr (Filter.Eventually.of_forall fun z hz => ?_))
    obtain ⟨ht1, hev⟩ := ht1_fn z hz
    have hzU : z ∈ U := hsub hz
    refine (Complex.continuous_re.continuousAt.tendsto.comp ht1).congr' (hev.mono fun n hn => ?_)
    simp only [Function.comp_apply, du, u_ext, Set.indicator_of_mem hn, Set.indicator_of_mem hzU,
      smul_eq_mul, c_seq, inv_inv, Complex.mul_re, Complex.sub_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    ring
  have him_aem : AEMeasurable (fun z => (deriv f z).im) (volume.restrict U₁) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop hdv_meas
      ((ae_restrict_iff' hU₁.measurableSet).mpr (Filter.Eventually.of_forall fun z hz => ?_))
    obtain ⟨ht1, hev⟩ := ht1_fn z hz
    have hzU : z ∈ U := hsub hz
    refine (Complex.continuous_im.continuousAt.tendsto.comp ht1).congr' (hev.mono fun n hn => ?_)
    simp only [Function.comp_apply, dv, v_ext, Set.indicator_of_mem hn, Set.indicator_of_mem hzU,
      smul_eq_mul, c_seq, inv_inv, Complex.mul_im, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    ring
  have hnum_aem : AEMeasurable (fun z => Complex.normSq (deriv f z)) (volume.restrict U₁) := by
    have h1 : AEMeasurable (fun z => (deriv f z).re * (deriv f z).re + (deriv f z).im * (deriv f z).im)
        (volume.restrict U₁) := (hre_aem.mul hre_aem).add (him_aem.mul him_aem)
    exact h1.congr (Filter.Eventually.of_forall fun z => (Complex.normSq_apply (deriv f z)).symm)
  have hden_aem : AEMeasurable (fun z => (Complex.normSq (f z))⁻¹) (volume.restrict U₁) :=
    ((Complex.continuous_normSq.comp_continuousOn (hf.continuousOn.mono hsub)).inv₀
      (fun z hz => (Complex.normSq_pos.mpr (hne z hz)).ne')).aemeasurable hU₁.measurableSet
  have hquot : AEMeasurable
      (fun z => ENNReal.ofReal (Complex.normSq (deriv f z) * (Complex.normSq (f z))⁻¹))
      (volume.restrict U₁) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hnum_aem.mul hden_aem)
  exact hquot.congr (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [← div_eq_mul_inv, ← map_div₀ Complex.normSq])

end Helpers

/-! ### Bubble branch energy equality -/

section BubbleEnergy

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

theorem cr_bubble (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (c : a.tree.Branch)
    (hc : a.tree.pieceOf c = i) (hbub : c ≠ a.tree.main i) :
    let p_c := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
    CR (tameJAt σ p_c) AN.riemannSphereSurface (a.building.map i c) := by
  letI := M.symp.manifold
  intro p_c
  have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c = Set.univ := by
    simp [AN.cylinderDomain, hbub]
  have hsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact a.building.map_smooth i c hc
  refine ⟨hsmooth, fun z v => ?_⟩
  have heq := congrArg Prod.fst (a.equation i c hc z (by rw [hdom]; trivial) v)
  have hZ_const : (fun y : AN.RiemannSphere => (a.tree.cylinder i c y).coord) =
      fun _ => (a.tree.cylinder i c default).coord := by
    funext y
    rw [cylinder_bubble_const a.tree i c hc hbub y default]
  have hd_zero : cylinderDifferential a.tree i c z v = (0, 0) := by
    unfold cylinderDifferential
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : AN.RiemannSphere => (a.tree.cylinder i c y).coord) z = 0 := by
      rw [hZ_const]
      exact (hasMFDerivAt_const (a.tree.cylinder i c default).coord z).mfderiv
    simp [hm]
  have hcyl_eq : a.tree.cylinder i c z = a.tree.cylinder i c default :=
    cylinder_bubble_const a.tree i c hc hbub z default
  rw [hd_zero, hcyl_eq] at heq
  simp only [floerJ, cylinderJ, cylinderA, zero_smul, smul_zero, sub_zero, add_zero] at heq
  exact heq.symm

theorem surfaceEnergy_le_localEnergy_of_injOn {J : GW.TameJ M}
    {f : AN.RiemannSphere → X} (hf : CR J AN.riemannSphereSurface f)
    {φ : ℂ → AN.RiemannSphere} {U K : Set ℂ} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (hK : MeasurableSet K) (hKU : K ⊆ U) :
    GW.surfaceEnergy J AN.riemannSphereSurface f (φ '' K) ≤ GW.localEnergy J (f ∘ φ) K := by
  classical
  unfold GW.surfaceEnergy
  refine iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 => ?_
  let Q : AN.RiemannSphere → Set ℂ := fun z =>
    K ∩ ((U ∩ φ ⁻¹' (chartAt ℂ z).source) ∩ (fun w => chartAt ℂ z (φ w)) ⁻¹' V z)
  have hQ_meas : ∀ z ∈ t, MeasurableSet (Q z) := by
    intro z hz
    have hO : IsOpen (U ∩ φ ⁻¹' (chartAt ℂ z).source) :=
      hφ.continuousOn.isOpen_inter_preimage hU (chartAt ℂ z).open_source
    have hcont : ContinuousOn (fun w => chartAt ℂ z (φ w)) (U ∩ φ ⁻¹' (chartAt ℂ z).source) :=
      (chartAt ℂ z).continuousOn.comp (hφ.continuousOn.mono inter_subset_left) fun w hw => hw.2
    exact hK.inter (measurableSet_inter_preimage hO hcont (h1 z hz).1)
  have hQ_sub : ∀ z, Q z ⊆ U ∩ φ ⁻¹' (chartAt ℂ z).source := fun z w hw => hw.2.1
  have himg : ∀ z ∈ t, (fun w => chartAt ℂ z (φ w)) '' Q z = V z := by
    intro z hz
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2.2
    · intro hy
      have hy_tgt : y ∈ (chartAt ℂ z).target := (h1 z hz).2.1 hy
      have hy_img : (chartAt ℂ z).symm y ∈ φ '' K := (h1 z hz).2.2 ⟨y, hy, rfl⟩
      obtain ⟨w, hwK, hw_eq⟩ := hy_img
      have hw_src : φ w ∈ (chartAt ℂ z).source := by
        rw [hw_eq]; exact (chartAt ℂ z).map_target hy_tgt
      have hch_eq : chartAt ℂ z (φ w) = y := by
        rw [hw_eq]; exact (chartAt ℂ z).right_inv hy_tgt
      exact ⟨w, ⟨hwK, ⟨hKU hwK, hw_src⟩, by simpa [hch_eq] using hy⟩, hch_eq⟩
  have hdisj : (t : Set AN.riemannSphereSurface.carrier).PairwiseDisjoint Q := by
    intro a ha b hb hab
    change Disjoint (Q a) (Q b)
    rw [Set.disjoint_left]
    intro w hwa hwb
    have ha_mem : φ w ∈ (chartAt ℂ a).symm '' V a :=
      ⟨chartAt ℂ a (φ w), hwa.2.2, (chartAt ℂ a).left_inv hwa.2.1.2⟩
    have hb_mem : φ w ∈ (chartAt ℂ b).symm '' V b :=
      ⟨chartAt ℂ b (φ w), hwb.2.2, (chartAt ℂ b).left_inv hwb.2.1.2⟩
    exact (h2 ha hb hab).le_bot ⟨ha_mem, hb_mem⟩
  have hterm : ∀ z ∈ t, GW.localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) =
      GW.localEnergy J (f ∘ φ) (Q z) := by
    intro z hz
    have hch := localEnergy_chart J hf hU hφ hinj z (hQ_meas z hz) (hQ_sub z)
    rw [← himg z hz]
    exact hch.2
  calc ∑ z ∈ t, GW.localEnergy J (f ∘ (chartAt ℂ z).symm) (V z)
      = ∑ z ∈ t, GW.localEnergy J (f ∘ φ) (Q z) := Finset.sum_congr rfl hterm
    _ = GW.localEnergy J (f ∘ φ) (⋃ z ∈ t, Q z) := by
        unfold GW.localEnergy
        exact (lintegral_biUnion_finset hdisj hQ_meas _).symm
    _ ≤ GW.localEnergy J (f ∘ φ) K := by
        unfold GW.localEnergy
        exact lintegral_mono_set (iUnion₂_subset fun z _ w hw => hw.1)

private lemma floerEnergyOn_bubble_eq_surface (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch)
    (hbub : c ≠ a.tree.main (a.tree.pieceOf c)) (A : Set AN.RiemannSphere) :
    floerEnergyOn σ a.toData ((fun x => (c, x)) '' A) =
      GW.surfaceEnergy
        (tameJAt σ (a.line.line (a.tree.pieceOf c)
          (a.tree.cylinder (a.tree.pieceOf c) c (default : AN.RiemannSphere)).2))
        AN.riemannSphereSurface (a.building.map (a.tree.pieceOf c) c) A := by
  set S : Set a.tree.Preimage := (fun x => (c, x)) '' A
  have hmain_zero : ∀ j : Fin k, mainPieceFloerEnergyOn σ a.toData j S = 0 := by
    intro j
    unfold mainPieceFloerEnergyOn
    dsimp only [FloerTrajectory.toData]
    have hempty : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} = ∅ := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hmem
      rcases hmem with ⟨x, _, hpair⟩
      have hce : c = a.tree.main j := congrArg Prod.fst hpair
      have hij : a.tree.pieceOf c = j := by rw [hce, a.tree.main_piece j]
      exact hbub (hij ▸ hce)
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hbub_zero : ∀ c' : a.tree.Branch, c' ≠ c → bubbleBranchEnergyOn σ a.toData c' S = 0 := by
    intro c' hc'
    unfold bubbleBranchEnergyOn
    have hempty : {x : AN.RiemannSphere | (c', x) ∈ S} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _, hpair⟩
      exact hc' (congrArg Prod.fst hpair).symm
    rw [hempty]
    unfold GW.surfaceEnergy
    refine le_antisymm (iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun _ => ?_) (zero_le _)
    exact (Finset.sum_eq_zero fun z hz => by
      have hVempty : V z = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hw
        exact (h1 z hz).2.2 ⟨w, hw, rfl⟩
      rw [hVempty]
      unfold GW.localEnergy
      rw [Measure.restrict_empty, lintegral_zero_measure]).le
  have hfilt : c ∈ Finset.univ.filter (fun c' : a.toData.tree.Branch =>
      c' ≠ a.toData.tree.main (a.toData.tree.pieceOf c')) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, hbub⟩
  have hset_c : {x : AN.RiemannSphere | (c, x) ∈ S} = A := by
    ext x
    simp [S]
  have hsum_bub : ∑ c' ∈ Finset.univ.filter (fun c' : a.toData.tree.Branch =>
      c' ≠ a.toData.tree.main (a.toData.tree.pieceOf c')),
      bubbleBranchEnergyOn σ a.toData c' S = bubbleBranchEnergyOn σ a.toData c S :=
    Finset.sum_eq_single c (fun c' _ hc' => hbub_zero c' hc') (fun h => absurd hfilt h)
  unfold floerEnergyOn
  rw [Finset.sum_eq_zero (fun j _ => hmain_zero j), zero_add, hsum_bub]
  unfold bubbleBranchEnergyOn
  rw [hset_c]
  rfl

theorem surfaceEnergy_eq_localEnergy_of_injOn {J : GW.TameJ M}
    {f : AN.RiemannSphere → X} (hf : CR J AN.riemannSphereSurface f)
    {φ : ℂ → AN.RiemannSphere} {U K : Set ℂ} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (hK : MeasurableSet K) (hKU : K ⊆ U) :
    GW.surfaceEnergy J AN.riemannSphereSurface f (φ '' K) = GW.localEnergy J (f ∘ φ) K :=
  le_antisymm (surfaceEnergy_le_localEnergy_of_injOn hf hU hφ hinj hK hKU)
    (localEnergy_le_surfaceEnergy (S := AN.riemannSphereSurface) J f hf hU hφ hinj hK hKU Subset.rfl)

private lemma floerEnergyOn_bubble_eq_local (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k)
    (c : a.tree.Branch) (hbub : c ≠ a.tree.main (a.tree.pieceOf c))
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (K : Set ℂ) (hK : MeasurableSet K) (hKU : K ⊆ U) :
    floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' K)) =
      GW.localEnergy
        (tameJAt σ (a.line.line (a.tree.pieceOf c)
          (a.tree.cylinder (a.tree.pieceOf c) c (default : AN.RiemannSphere)).2))
        (a.building.map (a.tree.pieceOf c) c ∘ φ) K :=
  (floerEnergyOn_bubble_eq_surface σ a c hbub (φ '' K)).trans
    (surfaceEnergy_eq_localEnergy_of_injOn
      (cr_bubble σ a (a.tree.pieceOf c) c rfl hbub) hU hφ hinj hK hKU)

private lemma floerEnergyOn_bubble_eq_local_at (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i) (hbub : c ≠ a.tree.main i)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (K : Set ℂ) (hK : MeasurableSet K) (hKU : K ⊆ U) :
    floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' K)) =
      GW.localEnergy
        (tameJAt σ (a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2))
        (a.building.map i c ∘ φ) K := by
  cases hc
  exact floerEnergyOn_bubble_eq_local σ a c hbub U hU φ hφ hinj K hK hKU

theorem floerEnergyOn_bubble_eq (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (s₀ : ℝ) (θ : TParam n)
    (hθ : paramMap n θ = a.line.line i s₀)
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i) (hbub : c ≠ a.tree.main i)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (hs : ∀ z ∈ U, |(a.tree.cylinder i c (φ z)).2 - s₀| < 1)
    (K : Set ℂ) (hK : MeasurableSet K) (hKU : K ⊆ U) :
    floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' K)) =
      GW.localEnergy (JBigTame σ)
        (fun z => mkPoint (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
          ((a.tree.cylinder i c (φ z)).2 - s₀) θ) K :=
  (floerEnergyOn_bubble_eq_local_at σ a i c hc hbub U hU φ hφ hinj K hK hKU).trans
    (bubble_energy_eq_proof σ a.tree a.line i c hc hbub s₀ θ hθ U hU φ hφ hs
      (a.building.map i c) K hKU).symm

end BubbleEnergy

/-! ### Main branch pointwise energy comparison -/

section MainPointwise

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

theorem omega_hamField_le_hamBoundM0 (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n) :
    M.symp.omega q.1 (hamFieldAt σ q) (fiberJAt σ q (hamFieldAt σ q)) ≤ hamBoundM0 σ := by
  have hb := (hamBoundM0_spec σ q (hamFieldAt σ q)).2
  set g := M.symp.omega q.1 (hamFieldAt σ q) (fiberJAt σ q (hamFieldAt σ q))
  by_cases hg : g = 0
  · rw [hg]; exact (hamBoundM0_pos σ).le
  · have hg_pos : 0 < g := by
      have hne : hamFieldAt σ q ≠ 0 := by
        intro h0; apply hg; simp [g, h0]
      exact σ.tame (paramAt q) q.1 (hamFieldAt σ q) hne
    have hmul : g * g ≤ g * hamBoundM0 σ := by nlinarith
    exact le_of_mul_le_mul_left hmul hg_pos

theorem omega_add_le_two (σ : AN.FloerHamiltonianSimplex M.symp n) (p : AN.FloerSimplex n)
    (x : X) (a b : TangentSpace 𝓘(ℝ, E) x) :
    let J := (σ.almostComplex p).endo x
    M.symp.omega x (a + b) (J (a + b)) ≤
      2 * M.symp.omega x a (J a) + 2 * M.symp.omega x b (J b) := by
  intro J
  have hnn : 0 ≤ M.symp.omega x (a - b) (J (a - b)) := by
    by_cases h : a - b = 0
    · rw [h]; simp
    · exact (σ.tame p x (a - b) h).le
  have hpar : M.symp.omega x (a + b) (J (a + b)) + M.symp.omega x (a - b) (J (a - b)) =
      2 * M.symp.omega x a (J a) + 2 * M.symp.omega x b (J b) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  linarith

theorem omega_sub_le_two (σ : AN.FloerHamiltonianSimplex M.symp n) (p : AN.FloerSimplex n)
    (x : X) (a b : TangentSpace 𝓘(ℝ, E) x) :
    let J := (σ.almostComplex p).endo x
    M.symp.omega x a (J a) ≤
      2 * M.symp.omega x (a + b) (J (a + b)) + 2 * M.symp.omega x b (J b) := by
  intro J
  have h := omega_add_le_two σ p x (a + b) (-b)
  simpa [map_neg] using h

theorem omega_complex_comb (σ : AN.FloerHamiltonianSimplex M.symp n) (p : AN.FloerSimplex n)
    (x : X) (v : TangentSpace 𝓘(ℝ, E) x) (ds dt : ℝ) :
    let J := (σ.almostComplex p).endo x
    M.symp.omega x (ds • v + dt • J v) (J (ds • v + dt • J v)) =
      (dt ^ 2 + ds ^ 2) * M.symp.omega x v (J v) := by
  intro J
  have hJsq : J (J v) = -v := (σ.almostComplex p).sq x v
  have hvv : M.symp.omega x v v = 0 := omega_self x v
  have hJJ : M.symp.omega x (J v) (J v) = 0 := omega_self x (J v)
  have hskew : M.symp.omega x (J v) v = -M.symp.omega x v (J v) := M.symp.skew x (J v) v
  simp only [map_add, _root_.map_smul, hJsq, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hvv, hJJ, hskew]
  ring

/-- `AN.floerEnergyDensity` of a solved trajectory on a main cylinder equals `ω(vs, J vs)`. -/
theorem floerEnergyDensity_main_eq (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    let U_cyl : ℝ × ℝ → X := fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)
    let U_C : ℂ → X := fun w => a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)
    let vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C (s + t * Complex.I) (1 : ℂ)
    AN.floerEnergyDensity σ (a.line.line i) U_cyl t s =
      M.symp.omega (U_C (s + t * Complex.I)) vs
        ((σ.almostComplex (a.line.line i s)).endo (U_C (s + t * Complex.I)) vs) := by
  letI := M.symp.manifold
  intro U_cyl U_C vs
  have heq_uncap : UncappedFloerEquation σ a.tree a.line a.building.map := a.equation
  have hres := main_equation a.tree a.line a.building.map a.building.map_smooth heq_uncap i Set.univ
  have hU_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U_C := contMDiffOn_univ.mp hres.1
  let w0 : ℂ := s + t * Complex.I
  have hw0_re : w0.re = s := by simp [w0]
  have hw0_im : w0.im = t := by simp [w0]
  have hU_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 := (hU_smooth w0).mdifferentiableAt (by simp)
  have hU_cyl_eq : U_cyl = fun r : ℝ × ℝ => U_C ((r.2 : ℂ) + (r.1 : ℂ) * Complex.I) := by
    ext ⟨t', s'⟩; simp [U_cyl, U_C]
  have hvs_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => U_C ((s' : ℂ) + (t : ℂ) * Complex.I)) s (1 : ℝ) = vs := by
    have hpath : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
    have hcomp := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) s
      hU_md.hasMFDerivAt hpath.hasFDerivAt.hasMFDerivAt
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U_C ∘ fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = vs
    rw [hcomp.mfderiv]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 ((1 : ℝ) • (1 : ℂ)) = vs
    rw [one_smul]
  have hvt_raw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => U_C ((s : ℂ) + (t' : ℂ) * Complex.I)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 Complex.I := by
    have hpath : HasDerivAt (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) Complex.I t := by
      have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      simpa using h1.const_add (s : ℂ)
    have hcomp := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E)) t
      hU_md.hasMFDerivAt hpath.hasFDerivAt.hasMFDerivAt
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U_C ∘ fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = _
    rw [hcomp.mfderiv]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 ((1 : ℝ) • Complex.I) = _
    rw [one_smul]
  have hfloer := hres.2 w0 (Set.mem_univ w0)
  rw [hw0_re, hw0_im, zero_add, one_mul] at hfloer
  have hvt_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => U_C ((s : ℂ) + (t' : ℂ) * Complex.I)) t (1 : ℝ) -
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (a.line.line i s) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (U_C w0) =
      (σ.almostComplex (a.line.line i s)).endo (U_C w0) vs := by
    rw [hvt_raw]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 Complex.I - _ = _
    rw [← hfloer]
    change ((σ.almostComplex (a.line.line i s)).endo (U_C w0) vs + _) - _ = _
    exact add_sub_cancel_right _ _
  rw [hU_cyl_eq]
  unfold AN.floerEnergyDensity
  dsimp only
  rw [hvs_eq, hvt_eq]
  set J := (σ.almostComplex (a.line.line i s)).endo (U_C w0)
  have hJsq : J (J vs) = -vs := (σ.almostComplex (a.line.line i s)).sq (U_C w0) vs
  rw [hJsq, map_neg, M.symp.skew (U_C w0) (J vs) vs]
  ring

/-- Pointwise lower and upper energy density bounds on a main branch. -/
theorem main_energyDensity_bounds (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (s₀ : ℝ) (θ : TParam n)
    (hθ : paramMap n θ = a.line.line i s₀)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U)
    (hdom : ∀ z ∈ U, φ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i))
    (hs : ∀ z ∈ U, |(a.tree.cylinder i (a.tree.main i) (φ z)).2 - s₀| < 1)
    {z : ℂ} (hz : z ∈ U) (t_real : ℝ)
    (ht_real : (t_real : AN.AngleCircle) = (a.tree.cylinder i (a.tree.main i) (φ z)).1) :
    let c := a.tree.main i
    let v : ℂ → XBig X n := fun w =>
      mkPoint (a.building.map i c (φ w)) (a.tree.cylinder i c (φ w)).1
        ((a.tree.cylinder i c (φ w)).2 - s₀) θ
    let dA := cylinderDifferential a.tree i c (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))
    let jac := dA.1 ^ 2 + dA.2 ^ 2
    let U_cyl : ℝ × ℝ → X := fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)
    let s_real := (a.tree.cylinder i c (φ z)).2
    jac * AN.floerEnergyDensity σ (a.line.line i) U_cyl t_real s_real ≤
      C_lower * GW.energyDensity (JBigTame σ) v z ∧
    GW.energyDensity (JBigTame σ) v z ≤
      C_upper σ * (jac * AN.floerEnergyDensity σ (a.line.line i) U_cyl t_real s_real + jac) := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  intro c v dA jac U_cyl s_real
  -- Step 1: Compute `mfderiv v z 1`
  have hφ_real : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z :=
    contMDiffAt_real ((hφ z hz).contMDiffAt (hU.mem_nhds hz))
  have hu_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) (φ z) :=
    (a.building.map_smooth i c (a.tree.main_piece i) (φ z) (hdom z hz)).contMDiffAt
      ((isOpen_cylinderDomain a.tree i c).mem_nhds (hdom z hz))
  have hT_has := (hasMFDerivAt_cylTorus a.tree i c (a.tree.main_piece i) s₀ (hdom z hz)).mdifferentiableAt.hasMFDerivAt
  have huφ_has := (hu_at.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hφ_real.mdifferentiableAt (by simp)).hasMFDerivAt
  have hTφ_has := hT_has.comp z (hφ_real.mdifferentiableAt (by simp)).hasMFDerivAt
  let θP : ParamTorus n := (θ, fun _ => CircleL.proj 0)
  have hv_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z
      (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)).prod
        (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus a.tree i c s₀) (φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)).prod 0)) :=
    hasMFDerivAt_prodMk huφ_has (hasMFDerivAt_prodMk hTφ_has (hasMFDerivAt_const θP z))
  set ξ_x : TangentSpace 𝓘(ℝ, E) (a.building.map i c (φ z)) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))
  have hv_d1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ) = (ξ_x, dA, (0, 0)) := by
    rw [hv_has.mfderiv]
    change (ξ_x, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus a.tree i c s₀) (φ z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ)), (0, 0)) = _
    rw [mfderiv_cylTorus_apply a.tree i c (a.tree.main_piece i) s₀ (hdom z hz)]
  -- Step 2: Express `ξ_x` in terms of `vs` and `hamFieldAt` via `liftC` and local `log`
  set w0 : ℂ := s_real + t_real * Complex.I
  have hlift_w0 : liftC a.tree i w0 = φ z := by
    have h1 : a.tree.cylinder i c (liftC a.tree i w0) = a.tree.cylinder i c (φ z) := by
      rw [liftC_cyl]
      ext
      · simpa [w0] using ht_real
      · simp [w0, s_real]
    have hmem1 := liftC_mem a.tree i w0
    have hmem2 := hdom z hz
    have heq_sub : (⟨liftC a.tree i w0, (mem_mainOpen a.tree i _).mp hmem1⟩ :
        {x : AN.RiemannSphere // x ≠ a.tree.negEnd i ∧ x ≠ a.tree.posEnd i}) =
        ⟨φ z, (mem_mainOpen a.tree i _).mp hmem2⟩ :=
      (a.tree.mainEquiv i).injective h1
    exact congrArg Subtype.val heq_sub
  let Z : AN.RiemannSphere → ℂ := fun y => (a.tree.cylinder i c y).coord
  let h_log : ℂ → ℂ := fun ζ => w0 + Complex.log (Z (φ ζ) / Z (φ z))
  have hlog_eq : ∀ᶠ ζ in 𝓝 z, liftC a.tree i (h_log ζ) = φ ζ := by
    have hZ_contAt : ContinuousAt (Z ∘ φ) z :=
      ((a.tree.cylinder_holomorphic i c (a.tree.main_piece i)).continuousOn.continuousAt
        ((isOpen_cylinderDomain a.tree i c).mem_nhds (hdom z hz))).comp hφ_real.continuousAt
    have hq_contAt : ContinuousAt (fun ζ => Z (φ ζ) / Z (φ z)) z := hZ_contAt.div_const (Z (φ z))
    have hq_z : Z (φ z) / Z (φ z) ∈ Complex.slitPlane := by
      rw [div_self (AN.Cylinder.coord_ne_zero _)]; exact Complex.one_mem_slitPlane
    have hmem_slit : ∀ᶠ ζ in 𝓝 z, Z (φ ζ) / Z (φ z) ∈ Complex.slitPlane :=
      hq_contAt.eventually (Complex.isOpen_slitPlane.mem_nhds hq_z)
    filter_upwards [hU.mem_nhds hz, hmem_slit] with ζ hζU hζ_slit
    have hZ_eq : mainZ a.tree i (liftC a.tree i (h_log ζ)) = mainZ a.tree i (φ ζ) := by
      rw [liftC_exp]
      change Complex.exp (w0 + Complex.log (Z (φ ζ) / Z (φ z))) = Z (φ ζ)
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hζ_slit)]
      have hexp_w0 : Complex.exp w0 = Z (φ z) := by
        rw [← liftC_exp a.tree i w0, hlift_w0]; rfl
      rw [hexp_w0, mul_div_cancel₀ _ (AN.Cylinder.coord_ne_zero _)]
    have hcyl_eq : a.tree.cylinder i c (liftC a.tree i (h_log ζ)) = a.tree.cylinder i c (φ ζ) :=
      AN.Cylinder.coord_injective hZ_eq
    have heq_sub : (⟨liftC a.tree i (h_log ζ), (mem_mainOpen a.tree i _).mp (liftC_mem a.tree i _)⟩ :
        {x : AN.RiemannSphere // x ≠ a.tree.negEnd i ∧ x ≠ a.tree.posEnd i}) =
        ⟨φ ζ, (mem_mainOpen a.tree i _).mp (hdom ζ hζU)⟩ :=
      (a.tree.mainEquiv i).injective hcyl_eq
    exact congrArg Subtype.val heq_sub
  let U_C : ℂ → X := fun w => a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)
  have hres := main_equation a.tree a.line a.building.map a.building.map_smooth a.equation i Set.univ
  have hU_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 :=
    ((contMDiffOn_univ.mp hres.1) w0).mdifferentiableAt (by simp)
  have hlog_z : h_log z = w0 := by
    simp [h_log, div_self (AN.Cylinder.coord_ne_zero _)]
  have hZ_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) := by
    have hZ_mdC := (a.tree.cylinder_holomorphic i c (a.tree.main_piece i) (φ z) (hdom z hz)).mdifferentiableAt
      ((isOpen_cylinderDomain a.tree i c).mem_nhds (hdom z hz))
    have h := hZ_mdC.hasMFDerivAt
    refine ⟨h.1.continuousWithinAt, ?_⟩
    have h2 := h.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
    exact (h2.restrictScalars ℝ).differentiableAt.differentiableWithinAt
  have hlog_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h_log z
      ((((1 : ℂ →L[ℂ] ℂ).smulRight (Z (φ z))⁻¹).restrictScalars ℝ).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z))) := by
    have hZφ_has := hZ_mdR.hasMFDerivAt.comp z (hφ_real.mdifferentiableAt (by simp)).hasMFDerivAt
    have hclog_has : HasDerivAt (fun w : ℂ => w0 + Complex.log (w / Z (φ z))) (Z (φ z))⁻¹ (Z (φ z)) := by
      have h1 : HasDerivAt (fun w : ℂ => w / Z (φ z)) (1 / Z (φ z)) (Z (φ z)) :=
        (hasDerivAt_id (Z (φ z))).div_const (Z (φ z))
      have hslit : Z (φ z) / Z (φ z) ∈ Complex.slitPlane := by
        rw [div_self (AN.Cylinder.coord_ne_zero _)]; exact Complex.one_mem_slitPlane
      refine ((h1.clog hslit).const_add w0).congr_deriv ?_
      rw [div_self (AN.Cylinder.coord_ne_zero _), div_one, one_div]
    exact HasMFDerivAt.comp (f := Z ∘ φ) (g := fun w : ℂ => w0 + Complex.log (w / Z (φ z)))
      z (hclog_has.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt hZφ_has
  have hcomp_eq : (a.building.map i c ∘ φ) =ᶠ[𝓝 z] (U_C ∘ h_log) := by
    filter_upwards [hlog_eq] with ζ hζ
    simp only [Function.comp_apply, U_C]
    change a.building.map i c (φ ζ) = a.building.map i c (liftC a.tree i (h_log ζ))
    rw [hζ]
  have hξ_eq_dU : ξ_x = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 ((dA.2 : ℂ) + (dA.1 : ℂ) * Complex.I) := by
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c ∘ φ) z (1 : ℂ) = ξ_x := by
      rw [huφ_has.mfderiv]; rfl
    rw [← h1, hcomp_eq.mfderiv_eq]
    have hUlog := (hlog_z ▸ hU_md.hasMFDerivAt).comp z hlog_has
    rw [hUlog.mfderiv]
    let w_val : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C (h_log z) (w_val * (Z (φ z))⁻¹) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 ((dA.2 : ℂ) + (dA.1 : ℂ) * Complex.I)
    rw [hlog_z]
    congr 1
    rw [← div_eq_mul_inv]
    exact (Complex.re_add_im _).symm
  -- Decompose `ξ_x = η + r` where `η = dA.2 • vs + dA.1 • J vs`, `r = (dA.1 / (2π)) • X_H`
  set vs : TangentSpace 𝓘(ℝ, E) (v z).1 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C w0 (1 : ℂ)
  have hq1 : (v z).1 = U_C w0 := by
    change a.building.map i c (φ z) = a.building.map i c (liftC a.tree i w0)
    rw [hlift_w0]
  have hp_eq : paramAt (v z) = a.line.line i s_real :=
    paramAt_mkPoint_eq_line a.line i (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
      s₀ s_real θ hθ (hs z hz)
  have hτ_eq : timeAt (v z) = ((t_real / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    change AN.unitCircleToAngle.symm (a.tree.cylinder i c (φ z)).1 = _
    rw [← ht_real]
    exact unitCircleToAngle_symm_mk t_real
  have hfloer_w0 := hres.2 w0 (Set.mem_univ w0)
  have hw0_re : w0.re = s_real := by simp [w0]
  have hw0_im : w0.im = t_real := by simp [w0]
  rw [hw0_re, hw0_im, zero_add, one_mul] at hfloer_w0
  have hξ_decomp : ξ_x = (dA.2 • vs + dA.1 • fiberJAt σ (v z) vs) +
      (dA.1 / (2 * Real.pi)) • hamFieldAt σ (v z) := by
    rw [hξ_eq_dU]
    have hc_decomp : (dA.2 : ℂ) + (dA.1 : ℂ) * Complex.I = dA.2 • (1 : ℂ) + dA.1 • Complex.I := by
      apply Complex.ext <;> simp
    rw [hc_decomp, map_add, _root_.map_smul, _root_.map_smul, ← hfloer_w0]
    have hJ_eq : (σ.almostComplex (a.line.line i s_real)).endo (U_C w0) = fiberJAt σ (v z) := by
      unfold fiberJAt; rw [hp_eq, hq1]
    have hX_eq : AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (a.line.line i s_real) y ((t_real / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (U_C w0) = hamFieldAt σ (v z) := by
      unfold hamFieldAt; rw [hp_eq, hτ_eq, hq1]
    rw [hJ_eq, hX_eq, smul_add, smul_smul, mul_one_div]
    change dA.2 • vs + (dA.1 • fiberJAt σ (v z) vs + (dA.1 / (2 * Real.pi)) • hamFieldAt σ (v z)) = _
    abel
  -- Step 3: Algebraic inequalities
  set η : TangentSpace 𝓘(ℝ, E) (v z).1 := dA.2 • vs + dA.1 • fiberJAt σ (v z) vs
  set r : TangentSpace 𝓘(ℝ, E) (v z).1 := (dA.1 / (2 * Real.pi)) • hamFieldAt σ (v z)
  have hη_eq : M.symp.omega (v z).1 η (fiberJAt σ (v z) η) =
      jac * AN.floerEnergyDensity σ (a.line.line i) U_cyl t_real s_real := by
    rw [floerEnergyDensity_main_eq σ a i t_real s_real]
    have h1 := omega_complex_comb σ (paramAt (v z)) (v z).1 vs dA.2 dA.1
    change M.symp.omega (v z).1 (dA.2 • vs + dA.1 • (σ.almostComplex (paramAt (v z))).endo (v z).1 vs)
      ((σ.almostComplex (paramAt (v z))).endo (v z).1
        (dA.2 • vs + dA.1 • (σ.almostComplex (paramAt (v z))).endo (v z).1 vs)) = _
    rw [h1]
    congr 1
    rw [hp_eq, hq1]
  have hr_le : M.symp.omega (v z).1 r (fiberJAt σ (v z) r) ≤ couplingC0 σ * jac := by
    have hscale : M.symp.omega (v z).1 r (fiberJAt σ (v z) r) =
        (dA.1 / (2 * Real.pi)) ^ 2 * M.symp.omega (v z).1 (hamFieldAt σ (v z))
          (fiberJAt σ (v z) (hamFieldAt σ (v z))) := by
      simp only [r, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hscale]
    have hM0 := omega_hamField_le_hamBoundM0 σ (v z)
    have hsq_nn : 0 ≤ (dA.1 / (2 * Real.pi)) ^ 2 := sq_nonneg _
    have h1 : (dA.1 / (2 * Real.pi)) ^ 2 * M.symp.omega (v z).1 (hamFieldAt σ (v z))
        (fiberJAt σ (v z) (hamFieldAt σ (v z))) ≤ (dA.1 / (2 * Real.pi)) ^ 2 * hamBoundM0 σ :=
      mul_le_mul_of_nonneg_left hM0 hsq_nn
    have h2 : (dA.1 / (2 * Real.pi)) ^ 2 * hamBoundM0 σ ≤ couplingC0 σ * jac := by
      unfold couplingC0
      have hdiv : (dA.1 / (2 * Real.pi)) ^ 2 * hamBoundM0 σ =
          (hamBoundM0 σ / (2 * Real.pi) ^ 2) * dA.1 ^ 2 := by ring
      rw [hdiv]
      have hM0_nn : 0 ≤ hamBoundM0 σ / (2 * Real.pi) ^ 2 := by
        have := hamBoundM0_pos σ; positivity
      have hjac_ge : dA.1 ^ 2 ≤ jac := by dsimp only [jac]; linarith [sq_nonneg dA.2]
      have hjac_nn : 0 ≤ jac := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
    linarith
  have hE_eq : GW.energyDensity (JBigTame σ) v z =
      M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) +
      M.symp.omega (v z).1 ξ_x (cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) dA) +
      weightK σ * jac := by
    unfold GW.energyDensity
    change omegaBig M n (weightK σ) (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ))
      (JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ))) = _
    rw [hv_d1, omegaBig_JBigEndo_apply]
    simp only [Pi.zero_apply, sq, mul_zero, add_zero, Finset.sum_const_zero]
    ring
  have hcA_bound := abs_omega_cylinderA_le σ (v z) ξ_x dA
  have hE_lower : (1 / 2) * M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) +
      (couplingC0 σ + 1) * jac ≤ GW.energyDensity (JBigTame σ) v z := by
    rw [hE_eq]
    have hneg : -(M.symp.omega (v z).1 ξ_x (cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) dA)) ≤
        (1 / 2) * M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) + couplingC0 σ * jac :=
      le_trans (neg_le_abs _) hcA_bound
    unfold weightK at *
    linarith
  have hE_upper : GW.energyDensity (JBigTame σ) v z ≤
      (3 / 2) * M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) +
        (weightK σ + couplingC0 σ) * jac := by
    rw [hE_eq]
    have hpos : M.symp.omega (v z).1 ξ_x (cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) dA) ≤
        (1 / 2) * M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) + couplingC0 σ * jac :=
      le_trans (le_abs_self _) hcA_bound
    linarith
  have hη_le : M.symp.omega (v z).1 η (fiberJAt σ (v z) η) ≤
      2 * M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) +
        2 * M.symp.omega (v z).1 r (fiberJAt σ (v z) r) := by
    have h := omega_sub_le_two σ (paramAt (v z)) (v z).1 η r
    change _ ≤ 2 * M.symp.omega (v z).1 (η + r) (fiberJAt σ (v z) (η + r)) + _ at h
    rwa [← hξ_decomp] at h
  have hξ_le : M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x) ≤
      2 * M.symp.omega (v z).1 η (fiberJAt σ (v z) η) +
        2 * M.symp.omega (v z).1 r (fiberJAt σ (v z) r) := by
    have h := omega_add_le_two σ (paramAt (v z)) (v z).1 η r
    change M.symp.omega (v z).1 (η + r) (fiberJAt σ (v z) (η + r)) ≤ _ at h
    rwa [← hξ_decomp] at h
  set A := M.symp.omega (v z).1 η (fiberJAt σ (v z) η)
  set B := M.symp.omega (v z).1 ξ_x (fiberJAt σ (v z) ξ_x)
  set R := M.symp.omega (v z).1 r (fiberJAt σ (v z) r)
  set E_v := GW.energyDensity (JBigTame σ) v z
  set K_w := weightK σ
  set C0 := couplingC0 σ
  set Cu := C_upper σ
  have hjac_nn : 0 ≤ jac := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC0_nn : 0 ≤ C0 := (couplingC0_pos σ).le
  have hη_nn : 0 ≤ A := by
    by_cases h : η = 0
    · change 0 ≤ M.symp.omega (v z).1 η (fiberJAt σ (v z) η)
      rw [h]; simp only [map_zero, LinearMap.zero_apply, le_refl]
    · exact (σ.tame (paramAt (v z)) (v z).1 η h).le
  have hC0jac_nn : 0 ≤ C0 * jac := mul_nonneg hC0_nn hjac_nn
  have hE_lower' : 1 / 2 * B + C0 * jac + jac ≤ E_v := by
    have := hE_lower; rw [add_mul, one_mul] at this; linarith
  have hE_upper' : E_v ≤ 3 / 2 * B + K_w * jac + C0 * jac := by
    have := hE_upper; rw [add_mul] at this; linarith
  constructor
  · unfold C_lower
    change jac * AN.floerEnergyDensity σ (a.line.line i) U_cyl t_real s_real ≤ 4 * E_v
    rw [← hη_eq]
    calc A ≤ 2 * B + 2 * R := hη_le
      _ ≤ 2 * B + 2 * (C0 * jac) := by linarith [hr_le]
      _ ≤ 2 * B + 4 * (C0 * jac) + 4 * jac := by linarith [hC0jac_nn, hjac_nn]
      _ = 4 * (1 / 2 * B + C0 * jac + jac) := by ring
      _ ≤ 4 * E_v := by linarith [hE_lower']
  · change E_v ≤ Cu * (jac * AN.floerEnergyDensity σ (a.line.line i) U_cyl t_real s_real + jac)
    rw [← hη_eq]
    have h1 : E_v ≤ 3 * A + (K_w + 4 * C0) * jac := by
      calc E_v ≤ 3 / 2 * B + K_w * jac + C0 * jac := hE_upper'
        _ ≤ 3 / 2 * (2 * A + 2 * R) + K_w * jac + C0 * jac := by linarith [hξ_le]
        _ ≤ 3 / 2 * (2 * A + 2 * (C0 * jac)) + K_w * jac + C0 * jac := by gcongr
        _ = 3 * A + (K_w + 4 * C0) * jac := by ring
    have h2 : 3 * A ≤ Cu * A := mul_le_mul_of_nonneg_right (le_max_left _ _) hη_nn
    have h3 : (K_w + 4 * C0) * jac ≤ Cu * jac := mul_le_mul_of_nonneg_right (le_max_right _ _) hjac_nn
    calc E_v ≤ 3 * A + (K_w + 4 * C0) * jac := h1
      _ ≤ Cu * A + Cu * jac := add_le_add h2 h3
      _ = Cu * (A + jac) := by ring

/-- Nonnegativity of `AN.floerEnergyDensity` on a main cylinder of a solved trajectory. -/
theorem floerEnergyDensity_main_nonneg (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    0 ≤ AN.floerEnergyDensity σ (a.line.line i)
      (fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)) t s := by
  rw [floerEnergyDensity_main_eq σ a i t s]
  let U_C : ℂ → X := fun w => a.tree.mainCylinderMap a.building.map i ((w.im : AN.AngleCircle), w.re)
  let vs : TangentSpace 𝓘(ℝ, E) (U_C (s + t * Complex.I)) :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U_C (s + t * Complex.I) (1 : ℂ)
  by_cases h0 : vs = 0
  · change 0 ≤ M.symp.omega (U_C (s + t * Complex.I)) vs _
    rw [h0]; simp
  · exact (σ.tame (a.line.line i s) (U_C (s + t * Complex.I)) vs h0).le

end MainPointwise

/-! ### Main branch change of variables and `holomorphic_and_energy` -/

section MainChangeOfVars

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Real coordinate map `z ↦ (t mod [a₀, a₀ + 2π), s)` on a main branch. -/
def mainCoordMap {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (φ : ℂ → AN.RiemannSphere)
    (a₀ : ℝ) (z : ℂ) : ℝ × ℝ :=
  ((AddCircle.equivIco (2 * Real.pi) a₀ (T.cylinder i (T.main i) (φ z)).1).val,
   (T.cylinder i (T.main i) (φ z)).2)

theorem det_cylDiff (ds dt : ℝ) :
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (dt • ContinuousLinearMap.fst ℝ ℝ ℝ + ds • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ds • ContinuousLinearMap.fst ℝ ℝ ℝ - dt • ContinuousLinearMap.snd ℝ ℝ ℝ)
    |L.det| = dt ^ 2 + ds ^ 2 := by
  intro L
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
  let b : Basis (Fin 2) ℝ (ℝ × ℝ) := Basis.ofEquivFun e
  have hdet : L.det = -(dt ^ 2 + ds ^ 2) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    rw [Matrix.det_fin_two]
    simp [L, b, e, LinearMap.toMatrix_apply]
    ring
  rw [hdet, abs_neg, abs_of_nonneg (by positivity)]

/-- Change of variables for `mainCoordMap T i φ a₀` on any measurable `S ⊆ U` avoiding the cut `a₀`. -/
theorem lintegral_mainCoordMap {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k)
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (φ : ℂ → AN.RiemannSphere) (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (hdom : ∀ z ∈ U, φ z ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i))
    (a₀ : ℝ) (hcut : ∀ z ∈ S, (T.cylinder i (T.main i) (φ z)).1 ≠ (a₀ : AN.AngleCircle))
    (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in (mainCoordMap T i φ a₀ '' S), g q =
      ∫⁻ z in S,
        ENNReal.ofReal
          ((cylinderDifferential T i (T.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).1 ^ 2 +
           (cylinderDifferential T i (T.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).2 ^ 2) *
        g (mainCoordMap T i φ a₀ z) := by
  let eC : ℂ ≃L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM
  let f : ℝ × ℝ → ℝ × ℝ := fun p => mainCoordMap T i φ a₀ (eC.symm p)
  let S' : Set (ℝ × ℝ) := eC '' S
  have hS'_meas : MeasurableSet S' := eC.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have himg_eq : f '' S' = mainCoordMap T i φ a₀ '' S := by
    ext q
    simp [f, S']
  have hfinj : Set.InjOn f S' := by
    rintro p₁ ⟨z₁, hz₁, rfl⟩ p₂ ⟨z₂, hz₂, rfl⟩ hfeq
    simp only [f, ContinuousLinearEquiv.symm_apply_apply] at hfeq
    unfold mainCoordMap at hfeq
    have hcyl : T.cylinder i (T.main i) (φ z₁) = T.cylinder i (T.main i) (φ z₂) := by
      refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst hfeq
        have hsub : AddCircle.equivIco (2 * Real.pi) a₀ (T.cylinder i (T.main i) (φ z₁)).1 =
            AddCircle.equivIco (2 * Real.pi) a₀ (T.cylinder i (T.main i) (φ z₂)).1 :=
          Subtype.ext h1
        exact (AddCircle.equivIco (2 * Real.pi) a₀).injective hsub
      · exact congrArg (Prod.snd : ℝ × ℝ → ℝ) hfeq
    have hφ_eq : φ z₁ = φ z₂ := by
      have h1 : (⟨φ z₁, (mem_mainOpen T i _).mp (hdom z₁ (hSU hz₁))⟩ :
          {x : AN.RiemannSphere // x ≠ T.negEnd i ∧ x ≠ T.posEnd i}) =
          ⟨φ z₂, (mem_mainOpen T i _).mp (hdom z₂ (hSU hz₂))⟩ :=
        (T.mainEquiv i).injective hcyl
      exact congrArg Subtype.val h1
    rw [hinj (hSU hz₁) (hSU hz₂) hφ_eq]
  -- Derivative of `f` at every `p ∈ S'`
  let L_at : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := fun p =>
    let z := eC.symm p
    let dA := cylinderDifferential T i (T.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))
    (dA.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + dA.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (dA.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - dA.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf_deriv : ∀ p ∈ S', HasFDerivWithinAt f (L_at p) S' p := by
    rintro p ⟨z, hzS, rfl⟩
    have hzU : z ∈ U := hSU hzS
    have hφ_real : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z :=
      contMDiffAt_real ((hφ z hzU).contMDiffAt (hU.mem_nhds hzU))
    have hφ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z :=
      ((hφ z hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
    -- `mainCoordMap T i φ a₀` agrees locally around `z` with `(t_val + (log(Z∘φ/Z(φ z))).im, s + (log(Z∘φ/Z(φ z))).re)`
    set t_val := (AddCircle.equivIco (2 * Real.pi) a₀ (T.cylinder i (T.main i) (φ z)).1).val
    have ht_mem : t_val ∈ Ico a₀ (a₀ + 2 * Real.pi) :=
      (AddCircle.equivIco (2 * Real.pi) a₀ (T.cylinder i (T.main i) (φ z)).1).property
    have ht_gt : a₀ < t_val := by
      rcases eq_or_lt_of_le ht_mem.1 with heq | hlt
      · exfalso
        apply hcut z hzS
        have h2 : ((t_val : ℝ) : AN.AngleCircle) = (T.cylinder i (T.main i) (φ z)).1 :=
          (AddCircle.equivIco (2 * Real.pi) a₀).symm_apply_apply _
        rw [← h2, ← heq]
      · exact hlt
    have ht_lt : t_val < a₀ + 2 * Real.pi := ht_mem.2
    let Z : AN.RiemannSphere → ℂ := fun y => (T.cylinder i (T.main i) y).coord
    let logQ : ℂ → ℂ := fun ζ => Complex.log (Z (φ ζ) / Z (φ z))
    have hZ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (φ z) :=
      (T.cylinder_holomorphic i (T.main i) (T.main_piece i) (φ z) (hdom z hzU)).mdifferentiableAt
        ((isOpen_cylinderDomain T i (T.main i)).mem_nhds (hdom z hzU))
    have hZφ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Z ∘ φ) z := hZ_mdC.comp z hφ_mdC
    have hZφ_diff : DifferentiableAt ℂ (Z ∘ φ) z :=
      mdifferentiableAt_iff_differentiableAt.mp hZφ_mdC
    have hlogQ_deriv : HasDerivAt logQ (deriv (Z ∘ φ) z / Z (φ z)) z := by
      have h1 : HasDerivAt (fun ζ => Z (φ ζ) / Z (φ z)) (deriv (Z ∘ φ) z / Z (φ z)) z :=
        hZφ_diff.hasDerivAt.div_const (Z (φ z))
      have hslit : Z (φ z) / Z (φ z) ∈ Complex.slitPlane := by
        rw [div_self (AN.Cylinder.coord_ne_zero _)]; exact Complex.one_mem_slitPlane
      refine (h1.clog hslit).congr_deriv ?_
      rw [div_self (AN.Cylinder.coord_ne_zero _), div_one]
    have hd_match : deriv (Z ∘ φ) z / Z (φ z) =
        (cylinderDifferential T i (T.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).2 +
        (cylinderDifferential T i (T.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).1 * Complex.I := by
      have h1 : deriv (Z ∘ φ) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ)) := by
        have hZ_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) := by
          have h := hZ_mdC.hasMFDerivAt
          refine ⟨h.1.continuousWithinAt, ?_⟩
          have h2 := h.2
          simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
          exact (h2.restrictScalars ℝ).differentiableAt.differentiableWithinAt
        have hcomp := (hZ_mdR.hasMFDerivAt.comp z (hφ_real.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z ∘ φ) z (1 : ℂ) = deriv (Z ∘ φ) z := by
          rw [mfderiv_eq_fderiv, (hZφ_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
          change (1 : ℂ) • deriv (Z ∘ φ) z = deriv (Z ∘ φ) z
          exact one_smul ℂ _
        rw [← h2, hcomp]
        rfl
      rw [h1]
      exact (Complex.re_add_im _).symm
    -- Local equality of `mainCoordMap` with `(t_val + (logQ ζ).im, s + (logQ ζ).re)`
    have hev_coord : mainCoordMap T i φ a₀ =ᶠ[𝓝 z]
        fun ζ => (t_val + (logQ ζ).im, (T.cylinder i (T.main i) (φ z)).2 + (logQ ζ).re) := by
      obtain ⟨t₁, ht₁, hev_cyl⟩ := cylinder_eventuallyEq_log T i (T.main i) (T.main_piece i) (hdom z hzU)
      have hev_cyl_φ : ∀ᶠ ζ in 𝓝 z,
          T.cylinder i (T.main i) (φ ζ) =
            (((t₁ + (logQ ζ).im : ℝ) : AN.AngleCircle),
             (T.cylinder i (T.main i) (φ z)).2 + (logQ ζ).re) :=
        hφ_real.continuousAt.eventually hev_cyl
      have hlogQ_0 : logQ z = 0 := by
        simp [logQ, div_self (AN.Cylinder.coord_ne_zero _)]
      have him_cont : ContinuousAt (fun ζ => t_val + (logQ ζ).im) z :=
        continuousAt_const.add (Complex.continuous_im.continuousAt.comp hlogQ_deriv.continuousAt)
      have him_mem : ∀ᶠ ζ in 𝓝 z, t_val + (logQ ζ).im ∈ Ioo a₀ (a₀ + 2 * Real.pi) :=
        him_cont.eventually (isOpen_Ioo.mem_nhds ⟨by simpa [hlogQ_0] using ht_gt,
          by simpa [hlogQ_0] using ht_lt⟩)
      have ht_eq_t1 : ((t_val : ℝ) : AN.AngleCircle) = ((t₁ : ℝ) : AN.AngleCircle) := by
        rw [ht₁]
        exact (AddCircle.equivIco (2 * Real.pi) a₀).symm_apply_apply _
      filter_upwards [hev_cyl_φ, him_mem] with ζ hζ_cyl hζ_mem
      unfold mainCoordMap
      rw [hζ_cyl]
      refine Prod.ext ?_ rfl
      have hangle : (((t₁ + (logQ ζ).im : ℝ) : AN.AngleCircle)) =
          (((t_val + (logQ ζ).im : ℝ) : AN.AngleCircle)) := by
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, ht_eq_t1]
      rw [hangle]
      exact congrArg Subtype.val ((AddCircle.equivIco (2 * Real.pi) a₀).apply_symm_apply
        ⟨t_val + (logQ ζ).im, ⟨hζ_mem.1.le, hζ_mem.2⟩⟩)
    -- Compute `HasFDerivAt` of `ζ ↦ (t_val + (logQ ζ).im, s + (logQ ζ).re)` composed with `eC.symm`
    have hf_ev : f =ᶠ[𝓝 (eC z)] fun q =>
        (t_val + (logQ (eC.symm q)).im, (T.cylinder i (T.main i) (φ z)).2 + (logQ (eC.symm q)).re) := by
      have hcont : ContinuousAt eC.symm (eC z) := eC.symm.continuous.continuousAt
      have hev_z : mainCoordMap T i φ a₀ =ᶠ[𝓝 (eC.symm (eC z))]
          fun ζ => (t_val + (logQ ζ).im, (T.cylinder i (T.main i) (φ z)).2 + (logQ ζ).re) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hev_coord
      exact hcont.eventually hev_z
    have hlog_fd : HasFDerivAt (fun q => logQ (eC.symm q))
        ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv (Z ∘ φ) z / Z (φ z))).restrictScalars ℝ).comp
          eC.symm.toContinuousLinearMap) (eC z) := by
      have h1 : HasFDerivAt logQ (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv (Z ∘ φ) z / Z (φ z))).restrictScalars ℝ)
          (eC.symm (eC z)) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hlogQ_deriv.hasFDerivAt.restrictScalars ℝ
      exact h1.comp (eC z) eC.symm.toContinuousLinearMap.hasFDerivAt
    have hfd_pair : HasFDerivAt
        (fun q => (t_val + (logQ (eC.symm q)).im, (T.cylinder i (T.main i) (φ z)).2 + (logQ (eC.symm q)).re))
        (L_at (eC z)) (eC z) := by
      have h1 := (hasFDerivAt_const t_val (eC z)).add (Complex.imCLM.hasFDerivAt.comp (eC z) hlog_fd)
      have h2 := (hasFDerivAt_const (T.cylinder i (T.main i) (φ z)).2 (eC z)).add
        (Complex.reCLM.hasFDerivAt.comp (eC z) hlog_fd)
      convert h1.prod h2 using 1
      dsimp only [L_at]
      rw [ContinuousLinearEquiv.symm_apply_apply]
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      simp only [ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul,
        zero_add, Complex.imCLM_apply, Complex.reCLM_apply, hd_match,
        ContinuousLinearEquiv.coe_coe]
      have heC_xy : eC.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [eC]
      rw [heC_xy]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    exact (hfd_pair.congr_of_eventuallyEq hf_ev).hasFDerivWithinAt
  rw [← himg_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS'_meas hf_deriv hfinj]
  -- Transport integral from `S' = eC '' S` back to `S` via `volume_preserving_equivRealProdCLM`
  have hvp : MeasurePreserving eC volume volume := volume_preserving_equivRealProdCLM
  have htrans := hvp.setLIntegral_comp_preimage_emb eC.toHomeomorph.measurableEmbedding
    (fun p => ENNReal.ofReal |(L_at p).det| * g (f p)) S'
  have hpre : eC ⁻¹' S' = S := Set.preimage_image_eq S eC.injective
  rw [hpre] at htrans
  rw [← htrans]
  refine setLIntegral_congr_fun hS (Filter.Eventually.of_forall fun z _ => ?_)
  simp only [Function.comp_apply, f, ContinuousLinearEquiv.symm_apply_apply]
  congr 2
  exact det_cylDiff _ _

/-- Complete Stage 2 energy + holomorphy theorem (`holomorphic_and_energy` field of `FloerGraphTarget`). -/
theorem holomorphic_and_energy_proof (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (s₀ : ℝ) (θ : TParam n)
    (hθ : paramMap n θ = a.line.line i s₀)
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U) (hinj : Set.InjOn φ U)
    (hdom : ∀ z ∈ U, φ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c)
    (hs : ∀ z ∈ U, |(a.tree.cylinder i c (φ z)).2 - s₀| < 1) :
    let v : ℂ → XBig X n := fun z =>
      mkPoint (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
        ((a.tree.cylinder i c (φ z)).2 - s₀) θ
    GW.HolomorphicOn (JBigTame σ) v U ∧
    (∀ (K : Set ℂ), MeasurableSet K → K ⊆ U →
      floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' K)) ≤
        ENNReal.ofReal C_lower * GW.localEnergy (JBigTame σ) v K) ∧
    (∀ (t_star : AN.AngleCircle) (s_star ε : ℝ), 0 < ε → ε < 1 / 2 →
      (c = a.tree.main i → ∀ z ∈ U,
        dist (a.tree.cylinder i c (φ z)).1 t_star < ε ∧
        |(a.tree.cylinder i c (φ z)).2 - s_star| < ε) →
      GW.localEnergy (JBigTame σ) v U ≤
        ENNReal.ofReal (C_upper σ) *
          (floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' U)) +
            ENNReal.ofReal ((2 * ε) ^ 2))) := by
  intro v
  refine ⟨lift_holomorphicOn σ a i s₀ θ hθ c hc U hU φ hφ hdom hs, ?_, ?_⟩
  · -- Part 2: Lower bound `floerEnergyOn ≤ C_lower * localEnergy J_big v K`
    intro K hK hKU
    by_cases hc_main : c = a.tree.main i
    · subst hc_main
      -- On the main branch, only `mainPieceFloerEnergyOn σ a.toData i` is nonzero!
      set S : Set a.tree.Preimage := (fun x => (a.tree.main i, x)) '' (φ '' K)
      have hother_main : ∀ j : Fin k, j ≠ i → mainPieceFloerEnergyOn σ a.toData j S = 0 := by
        intro j hji
        unfold mainPieceFloerEnergyOn
        dsimp only [FloerTrajectory.toData]
        have hempty : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
            (a.tree.main j, ((a.tree.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S} = ∅ := by
          ext q
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hmem
          rcases hmem with ⟨_, _, hpair⟩
          exact hji (a.tree.main_injective (congrArg Prod.fst hpair).symm)
        rw [hempty]; simp
      have hbub_all_zero : ∀ c' ∈ Finset.univ.filter (fun c' : a.toData.tree.Branch =>
          c' ≠ a.toData.tree.main (a.toData.tree.pieceOf c')), bubbleBranchEnergyOn σ a.toData c' S = 0 := by
        intro c' hc'
        rw [Finset.mem_filter] at hc'
        unfold bubbleBranchEnergyOn
        have hempty : {x : AN.RiemannSphere | (c', x) ∈ S} = ∅ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, hpair⟩
          have hce : c' = a.tree.main i := (congrArg Prod.fst hpair).symm
          have hpi : a.tree.pieceOf c' = i := by rw [hce, a.tree.main_piece i]
          exact hc'.2 (by change c' = a.tree.main (a.tree.pieceOf c'); rw [hpi]; exact hce)
        rw [hempty]
        unfold GW.surfaceEnergy
        refine le_antisymm (iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun _ => ?_) (zero_le _)
        exact (Finset.sum_eq_zero fun z hz => by
          have hVempty : V z = ∅ := by
            ext w
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hw
            exact (h1 z hz).2.2 ⟨w, hw, rfl⟩
          rw [hVempty]; simp [GW.localEnergy]).le
      have hfloer_eq : floerEnergyOn σ a.toData S = mainPieceFloerEnergyOn σ a.toData i S := by
        unfold floerEnergyOn
        rw [Finset.sum_eq_single i (fun j _ hji => hother_main j hji) (fun h => absurd (Finset.mem_univ i) h),
          Finset.sum_eq_zero hbub_all_zero, add_zero]
      rw [hfloer_eq]
      -- Split `K` into `K₁` (avoiding `t = 0`) and `K₂` (`t = 0`)
      set K₁ : Set ℂ := K ∩ {z | (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ (0 : AN.AngleCircle)}
      have hK₁_meas : MeasurableSet K₁ := by
        have hcont : ContinuousOn (fun z => (a.tree.cylinder i (a.tree.main i) (φ z)).1) U := by
          have hT := fun z (hz : z ∈ U) =>
            (contMDiffAt_cylTorus a.tree i (a.tree.main i) (a.tree.main_piece i) s₀ (hdom z hz)).continuousAt.comp
              (contMDiffAt_real ((hφ z hz).contMDiffAt (hU.mem_nhds hz))).continuousAt
          have h1 : ContinuousOn (fun z => (cylTorus a.tree i (a.tree.main i) s₀ (φ z)).1.val) U :=
            fun z hz => (continuous_induced_dom.comp continuous_fst).continuousAt.comp (hT z hz) |>.continuousWithinAt
          exact h1
        have hopen : IsOpen (U ∩ {z | (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ (0 : AN.AngleCircle)}) :=
          hcont.isOpen_inter_preimage hU isOpen_angleCircle_ne_zero
        have heq : K₁ = K ∩ (U ∩ {z | (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ (0 : AN.AngleCircle)}) := by
          ext z; exact ⟨fun h => ⟨h.1, hKU h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
        rw [heq]
        exact hK.inter hopen.measurableSet
      let dom : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
      have hdom_sub : dom ⊆ mainCoordMap a.tree i φ 0 '' K₁ ∪ ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) := by
        intro q hq
        by_cases hq0 : q.1 = 0
        · exact Or.inr ⟨hq0, Set.mem_univ _⟩
        · left
          rcases hq.2 with ⟨x, ⟨z, hzK, rfl⟩, hpair⟩
          have hxeq : ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1 = φ z :=
            (congrArg Prod.snd hpair).symm
          have hcyl_q : a.tree.cylinder i (a.tree.main i) (φ z) = ((q.1 : AN.AngleCircle), q.2) := by
            have h1 : (⟨φ z, (mem_mainOpen a.tree i _).mp (hdom z (hKU hzK))⟩ :
                {y : AN.RiemannSphere // y ≠ a.tree.negEnd i ∧ y ≠ a.tree.posEnd i}) =
                (a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2) := Subtype.ext hxeq.symm
            have h2 := congrArg (a.tree.mainEquiv i) h1
            simpa using h2
          have hq_ne : (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ (0 : AN.AngleCircle) := by
            rw [hcyl_q]
            intro h0
            have hmem0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := ⟨le_rfl, by positivity⟩
            have hmemq : q.1 ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa using hq.1
            have h1 : AddCircle.equivIco (2 * Real.pi) 0 (q.1 : AN.AngleCircle) = ⟨q.1, hmemq⟩ :=
              (AddCircle.equivIco (2 * Real.pi) 0).apply_symm_apply ⟨q.1, hmemq⟩
            have h2 : AddCircle.equivIco (2 * Real.pi) 0 ((0 : ℝ) : AN.AngleCircle) = ⟨0, hmem0⟩ :=
              (AddCircle.equivIco (2 * Real.pi) 0).apply_symm_apply ⟨0, hmem0⟩
            have h3 : (q.1 : AN.AngleCircle) = ((0 : ℝ) : AN.AngleCircle) := h0
            rw [h3] at h1
            exact hq0 (congrArg Subtype.val (h1.symm.trans h2))
          refine ⟨z, ⟨hzK, hq_ne⟩, ?_⟩
          unfold mainCoordMap
          rw [hcyl_q]
          refine Prod.ext ?_ rfl
          exact congrArg Subtype.val ((AddCircle.equivIco (2 * Real.pi) 0).apply_symm_apply
            ⟨q.1, by simpa using hq.1⟩)
      have hzero_line : volume ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0 := volume_singleton_prod_univ
      let U_cyl : ℝ × ℝ → X := fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)
      let f_dens : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) U_cyl q.1 q.2)
      have hmain_le : mainPieceFloerEnergyOn σ a.toData i S ≤
          ∫⁻ q in (mainCoordMap a.tree i φ 0 '' K₁), f_dens q := by
        unfold mainPieceFloerEnergyOn
        calc ∫⁻ q in dom, f_dens q
            ≤ ∫⁻ q in (mainCoordMap a.tree i φ 0 '' K₁ ∪ ({(0 : ℝ)} ×ˢ Set.univ)), f_dens q :=
              lintegral_mono_set hdom_sub
          _ ≤ (∫⁻ q in (mainCoordMap a.tree i φ 0 '' K₁), f_dens q) +
              (∫⁻ q in ({(0 : ℝ)} ×ˢ Set.univ), f_dens q) :=
              lintegral_union_le _ _ _
          _ = ∫⁻ q in (mainCoordMap a.tree i φ 0 '' K₁), f_dens q := by
              rw [Measure.restrict_eq_zero.mpr hzero_line, lintegral_zero_measure, add_zero]
      rw [lintegral_mainCoordMap a.tree i hU hK₁_meas (inter_subset_left.trans hKU) φ hφ hinj hdom 0
        (fun z hz => hz.2) f_dens] at hmain_le
      calc mainPieceFloerEnergyOn σ a.toData i S
          ≤ ∫⁻ z in K₁, ENNReal.ofReal
              ((cylinderDifferential a.tree i (a.tree.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).1 ^ 2 +
               (cylinderDifferential a.tree i (a.tree.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).2 ^ 2) *
              f_dens (mainCoordMap a.tree i φ 0 z) := hmain_le
        _ ≤ ∫⁻ z in K₁, ENNReal.ofReal C_lower * ENNReal.ofReal (GW.energyDensity (JBigTame σ) v z) := by
            refine setLIntegral_mono_ae' hK₁_meas (Filter.Eventually.of_forall fun z hz => ?_)
            have hzU : z ∈ U := hKU hz.1
            have ht_eq : ((mainCoordMap a.tree i φ 0 z).1 : AN.AngleCircle) =
                (a.tree.cylinder i (a.tree.main i) (φ z)).1 :=
              (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply _
            have hb := (main_energyDensity_bounds σ a i s₀ θ hθ U hU φ hφ hdom hs hzU
              (mainCoordMap a.tree i φ 0 z).1 ht_eq).1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul C_lower_pos.le]
            exact ENNReal.ofReal_le_ofReal hb
        _ = ENNReal.ofReal C_lower * GW.localEnergy (JBigTame σ) v K₁ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
        _ ≤ ENNReal.ofReal C_lower * GW.localEnergy (JBigTame σ) v K := by
            gcongr; exact lintegral_mono_set inter_subset_left
    · -- Bubble branch: exact equality, and `1 ≤ C_lower = 4`
      rw [floerEnergyOn_bubble_eq σ a i s₀ θ hθ c hc hc_main U hU φ hφ hinj hs K hK hKU]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C_lower := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by unfold C_lower; norm_num)
      calc GW.localEnergy (JBigTame σ) v K
          = 1 * GW.localEnergy (JBigTame σ) v K := (one_mul _).symm
        _ ≤ ENNReal.ofReal C_lower * GW.localEnergy (JBigTame σ) v K := by gcongr
  · -- Part 3: Upper bound `localEnergy J_big v U ≤ C_upper * (floerEnergyOn + (2ε)²)`
    intro t_star s_star ε hε_pos hε_lt hbox
    by_cases hc_main : c = a.tree.main i
    · subst hc_main
      have hbox_U := hbox rfl
      -- Pointwise bound on `U`
      set S : Set a.tree.Preimage := (fun x => (a.tree.main i, x)) '' (φ '' U)
      let U_cyl : ℝ × ℝ → X := fun r => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2)
      let f_dens : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) U_cyl q.1 q.2)
      let jacFn : ℂ → ℝ := fun z =>
        (cylinderDifferential a.tree i (a.tree.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).1 ^ 2 +
        (cylinderDifferential a.tree i (a.tree.main i) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ))).2 ^ 2
      -- Step A: `∫_U jacFn ≤ (2ε)²` via `mainCoordMap` with cut `t₀ - π`
      obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective t_star
      have hU_avoid : ∀ z ∈ U, (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ ((t₀ - Real.pi : ℝ) : AN.AngleCircle) := by
        intro z hz heq
        have hdist_lt : dist ((t₀ - Real.pi : ℝ) : AN.AngleCircle) ((t₀ : ℝ) : AN.AngleCircle) < ε := by
          rw [← heq, ht₀]; exact (hbox_U z hz).1
        rw [angleCircle_dist_sub_pi t₀] at hdist_lt
        linarith [Real.pi_gt_three]
      have hbox_img : mainCoordMap a.tree i φ (t₀ - Real.pi) '' U ⊆
          Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (s_star - ε) (s_star + ε) := by
        rintro _ ⟨z, hz, rfl⟩
        dsimp only [mainCoordMap]
        refine ⟨?_, ?_⟩
        · -- `|t_val - t₀| < ε`
          set t_val := (AddCircle.equivIco (2 * Real.pi) (t₀ - Real.pi) (a.tree.cylinder i (a.tree.main i) (φ z)).1).val
          have ht_mem := (AddCircle.equivIco (2 * Real.pi) (t₀ - Real.pi) (a.tree.cylinder i (a.tree.main i) (φ z)).1).property
          have hsub_le : |t_val - t₀| ≤ Real.pi := by
            rw [abs_le]
            exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
          have hnorm : ‖((t_val - t₀ : ℝ) : AN.AngleCircle)‖ = |t_val - t₀| :=
            angleCircle_norm_coe_eq_abs hsub_le
          have ht_coe : (t_val : AN.AngleCircle) = (a.tree.cylinder i (a.tree.main i) (φ z)).1 :=
            (AddCircle.equivIco (2 * Real.pi) (t₀ - Real.pi)).symm_apply_apply _
          have hdist_eq : |t_val - t₀| = dist (a.tree.cylinder i (a.tree.main i) (φ z)).1 t_star := by
            rw [← hnorm, QuotientAddGroup.mk_sub, ht_coe, ht₀, ← dist_eq_norm]
          have habs : |t_val - t₀| < ε := hdist_eq ▸ (hbox_U z hz).1
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
        · have habs := (hbox_U z hz).2
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      have hjac_area : ∫⁻ z in U, ENNReal.ofReal (jacFn z) ≤ ENNReal.ofReal ((2 * ε) ^ 2) := by
        have hcov := lintegral_mainCoordMap a.tree i hU hU.measurableSet Subset.rfl φ hφ hinj hdom
          (t₀ - Real.pi) hU_avoid (fun _ => 1)
        simp only [mul_one, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
          Set.univ_inter, one_mul] at hcov
        rw [← hcov]
        calc volume (mainCoordMap a.tree i φ (t₀ - Real.pi) '' U)
            ≤ volume (Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (s_star - ε) (s_star + ε)) :=
              measure_mono hbox_img
          _ = ENNReal.ofReal ((t₀ + ε) - (t₀ - ε)) * ENNReal.ofReal ((s_star + ε) - (s_star - ε)) :=
              volume_Ioo_prod_Ioo _ _ _ _
          _ = ENNReal.ofReal ((2 * ε) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by linarith)]
              congr 1; ring
      -- Step B: Split `U = U₁ ∪ U₂` at `t = 0` to compare `∫_U jac * f_dens` with `mainPieceFloerEnergyOn`
      set U₁ : Set ℂ := U ∩ {z | (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ (0 : AN.AngleCircle)}
      set U₂ : Set ℂ := U ∩ {z | (a.tree.cylinder i (a.tree.main i) (φ z)).1 = (0 : AN.AngleCircle)}
      have hcont_t : ContinuousOn (fun z => (a.tree.cylinder i (a.tree.main i) (φ z)).1) U := by
        intro z hz
        have hT := (contMDiffAt_cylTorus a.tree i (a.tree.main i) (a.tree.main_piece i) s₀ (hdom z hz)).continuousAt.comp
          (contMDiffAt_real ((hφ z hz).contMDiffAt (hU.mem_nhds hz))).continuousAt
        exact ((continuous_induced_dom.comp continuous_fst).continuousAt.comp hT).continuousWithinAt
      have hU₁_open : IsOpen U₁ := hcont_t.isOpen_inter_preimage hU isOpen_angleCircle_ne_zero
      have hU₂_meas : MeasurableSet U₂ := by
        have : U₂ = U \ U₁ := by ext z; simp [U₁, U₂]
        rw [this]
        exact hU.measurableSet.diff hU₁_open.measurableSet
      have hU_union : U = U₁ ∪ U₂ := by
        ext z; by_cases h : (a.tree.cylinder i (a.tree.main i) (φ z)).1 = 0 <;> simp [U₁, U₂, h]
      -- On `U₂`, `mainCoordMap (-π)` maps `U₂` into `{0} × ℝ` (measure zero), so `localEnergy v U₂ = 0`!
      have hU₂_avoid : ∀ z ∈ U₂, (a.tree.cylinder i (a.tree.main i) (φ z)).1 ≠ ((-Real.pi : ℝ) : AN.AngleCircle) := by
        intro z hz heq
        rw [hz.2] at heq
        have hdist : dist ((0 : ℝ) : AN.AngleCircle) ((-Real.pi : ℝ) : AN.AngleCircle) = Real.pi :=
          angleCircle_dist_zero_neg_pi
        have h0 : dist ((0 : ℝ) : AN.AngleCircle) ((-Real.pi : ℝ) : AN.AngleCircle) = 0 := by
          rw [← heq]; exact dist_self _
        linarith [Real.pi_pos]
      have hU₂_img : mainCoordMap a.tree i φ (-Real.pi) '' U₂ ⊆ {(0 : ℝ)} ×ˢ (Set.univ : Set ℝ) := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨?_, Set.mem_univ _⟩
        unfold mainCoordMap
        rw [hz.2]
        have hmem0 : (0 : ℝ) ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact congrArg Subtype.val ((AddCircle.equivIco (2 * Real.pi) (-Real.pi)).apply_symm_apply ⟨0, hmem0⟩)
      have hU₂_zero : GW.localEnergy (JBigTame σ) v U₂ = 0 := by
        have hcov := lintegral_mainCoordMap a.tree i hU hU₂_meas inter_subset_left φ hφ hinj hdom
          (-Real.pi) hU₂_avoid (fun q => f_dens q + 1)
        have hvol0 : volume (mainCoordMap a.tree i φ (-Real.pi) '' U₂) = 0 :=
          measure_mono_null hU₂_img volume_singleton_prod_univ
        rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure] at hcov
        have hle : GW.localEnergy (JBigTame σ) v U₂ ≤ ENNReal.ofReal (C_upper σ) * 0 := by
          rw [hcov]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono_ae' hU₂_meas (Filter.Eventually.of_forall fun z hz => ?_)
          have ht_eq : ((mainCoordMap a.tree i φ (-Real.pi) z).1 : AN.AngleCircle) =
              (a.tree.cylinder i (a.tree.main i) (φ z)).1 :=
            (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply _
          have hb := (main_energyDensity_bounds σ a i s₀ θ hθ U hU φ hφ hdom hs hz.1
            (mainCoordMap a.tree i φ (-Real.pi) z).1 ht_eq).2
          have hjac_nn : 0 ≤ jacFn z := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hf_nn := floerEnergyDensity_main_nonneg σ a i
            (mainCoordMap a.tree i φ (-Real.pi) z).1 (mainCoordMap a.tree i φ (-Real.pi) z).2
          calc ENNReal.ofReal (GW.energyDensity (JBigTame σ) v z)
              ≤ ENNReal.ofReal (C_upper σ * (jacFn z * AN.floerEnergyDensity σ (a.line.line i) U_cyl
                  (mainCoordMap a.tree i φ (-Real.pi) z).1 (mainCoordMap a.tree i φ (-Real.pi) z).2 + jacFn z)) :=
                ENNReal.ofReal_le_ofReal hb
            _ = ENNReal.ofReal (C_upper σ) *
                  (ENNReal.ofReal (jacFn z) * (f_dens (mainCoordMap a.tree i φ (-Real.pi) z) + 1)) := by
                rw [ENNReal.ofReal_mul (C_upper_pos σ).le, mul_add, mul_one,
                  ENNReal.ofReal_add (mul_nonneg hjac_nn hf_nn) hjac_nn,
                  ENNReal.ofReal_mul hjac_nn]
        simpa using hle
      -- On `U₁`, `mainCoordMap 0 '' U₁ ⊆ dom`!
      let dom : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
      have hU₁_img_dom : mainCoordMap a.tree i φ 0 '' U₁ ⊆ dom := by
        rintro _ ⟨z, hz, rfl⟩
        have hmem := (AddCircle.equivIco (2 * Real.pi) 0 (a.tree.cylinder i (a.tree.main i) (φ z)).1).property
        refine ⟨by simpa using hmem, ?_⟩
        have hcyl_eq : ((mainCoordMap a.tree i φ 0 z).1 : AN.AngleCircle) =
            (a.tree.cylinder i (a.tree.main i) (φ z)).1 :=
          (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply _
        have hpt : ((a.tree.mainEquiv i).symm
            (((mainCoordMap a.tree i φ 0 z).1 : AN.AngleCircle), (mainCoordMap a.tree i φ 0 z).2)).1 = φ z := by
          have h1 : (((mainCoordMap a.tree i φ 0 z).1 : AN.AngleCircle), (mainCoordMap a.tree i φ 0 z).2) =
              a.tree.cylinder i (a.tree.main i) (φ z) := Prod.ext hcyl_eq rfl
          rw [h1]
          exact congrArg Subtype.val ((a.tree.mainEquiv i).symm_apply_apply
            ⟨φ z, (mem_mainOpen a.tree i _).mp (hdom z hz.1)⟩)
        rw [hpt]
        exact ⟨φ z, ⟨z, hz.1, rfl⟩, rfl⟩
      have hU₁_floer : ∫⁻ z in U₁, ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z) ≤
          floerEnergyOn σ a.toData S := by
        rw [← lintegral_mainCoordMap a.tree i hU hU₁_open.measurableSet inter_subset_left φ hφ hinj hdom
          0 (fun z hz => hz.2) f_dens]
        calc ∫⁻ q in (mainCoordMap a.tree i φ 0 '' U₁), f_dens q
            ≤ ∫⁻ q in dom, f_dens q := lintegral_mono_set hU₁_img_dom
          _ = mainPieceFloerEnergyOn σ a.toData i S := rfl
          _ ≤ ∑ j : Fin k, mainPieceFloerEnergyOn σ a.toData j S :=
              Finset.single_le_sum (f := fun j => mainPieceFloerEnergyOn σ a.toData j S)
                (fun _ _ => zero_le _) (Finset.mem_univ i)
          _ ≤ floerEnergyOn σ a.toData S := le_self_add
      have hjac_aem : AEMeasurable (fun z => ENNReal.ofReal (jacFn z)) (volume.restrict U₁) := by
        let Z : AN.RiemannSphere → ℂ := fun y => (a.tree.cylinder i (a.tree.main i) y).coord
        have hZφ_diffOn : DifferentiableOn ℂ (Z ∘ φ) U := by
          intro z hz
          have hZ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (φ z) :=
            (a.tree.cylinder_holomorphic i (a.tree.main i) (a.tree.main_piece i) (φ z) (hdom z hz)).mdifferentiableAt
              ((isOpen_cylinderDomain a.tree i (a.tree.main i)).mem_nhds (hdom z hz))
          have hφ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z :=
            ((hφ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
          exact (mdifferentiableAt_iff_differentiableAt.mp (hZ_mdC.comp z hφ_mdC)).differentiableWithinAt
        have heq_U₁ : ∀ z ∈ U₁, ENNReal.ofReal (jacFn z) =
            ENNReal.ofReal (Complex.normSq (deriv (Z ∘ φ) z / Z (φ z))) := by
          intro z hz
          have hzU : z ∈ U := hz.1
          have hφ_real : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z :=
            contMDiffAt_real ((hφ z hzU).contMDiffAt (hU.mem_nhds hzU))
          have hZ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (φ z) :=
            (a.tree.cylinder_holomorphic i (a.tree.main i) (a.tree.main_piece i) (φ z) (hdom z hzU)).mdifferentiableAt
              ((isOpen_cylinderDomain a.tree i (a.tree.main i)).mem_nhds (hdom z hzU))
          have hZφ_diff : DifferentiableAt ℂ (Z ∘ φ) z :=
            (hZφ_diffOn z hzU).differentiableAt (hU.mem_nhds hzU)
          have h1 : deriv (Z ∘ φ) z =
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ)) := by
            have hZ_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z (φ z) := by
              have h := hZ_mdC.hasMFDerivAt
              refine ⟨h.1.continuousWithinAt, ?_⟩
              have h2 := h.2
              simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
              exact (h2.restrictScalars ℝ).differentiableAt.differentiableWithinAt
            have hcomp := (hZ_mdR.hasMFDerivAt.comp z (hφ_real.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
            have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z ∘ φ) z (1 : ℂ) = deriv (Z ∘ φ) z := by
              rw [mfderiv_eq_fderiv, (hZφ_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
              change (1 : ℂ) • deriv (Z ∘ φ) z = deriv (Z ∘ φ) z
              exact one_smul ℂ _
            rw [← h2, hcomp]; rfl
          congr 1
          change _ = Complex.normSq (deriv (Z ∘ φ) z / Z (φ z))
          rw [h1, Complex.normSq_apply]
          simp only [jacFn, cylinderDifferential, Z]
          ring
        have haem_cont : AEMeasurable
            (fun z => ENNReal.ofReal (Complex.normSq (deriv (Z ∘ φ) z / Z (φ z))))
            (volume.restrict U₁) :=
          aemeasurable_normSq_deriv_div hU hU₁_open inter_subset_left hZφ_diffOn
            (fun z _ => AN.Cylinder.coord_ne_zero _)
        exact haem_cont.congr ((ae_restrict_iff' hU₁_open.measurableSet).mpr
          (Filter.Eventually.of_forall fun z hz => (heq_U₁ z hz).symm))
      have hU₁_le : GW.localEnergy (JBigTame σ) v U₁ ≤
          ENNReal.ofReal (C_upper σ) *
            ((∫⁻ z in U₁, ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z)) +
             (∫⁻ z in U₁, ENNReal.ofReal (jacFn z))) := by
        have hpoint : ∀ z ∈ U₁, ENNReal.ofReal (GW.energyDensity (JBigTame σ) v z) ≤
            ENNReal.ofReal (C_upper σ) *
              (ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z) +
                ENNReal.ofReal (jacFn z)) := by
          intro z hz
          have ht_eq : ((mainCoordMap a.tree i φ 0 z).1 : AN.AngleCircle) =
              (a.tree.cylinder i (a.tree.main i) (φ z)).1 :=
            (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply _
          have hb := (main_energyDensity_bounds σ a i s₀ θ hθ U hU φ hφ hdom hs hz.1
            (mainCoordMap a.tree i φ 0 z).1 ht_eq).2
          have hjac_nn : 0 ≤ jacFn z := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hf_nn := floerEnergyDensity_main_nonneg σ a i
            (mainCoordMap a.tree i φ 0 z).1 (mainCoordMap a.tree i φ 0 z).2
          calc ENNReal.ofReal (GW.energyDensity (JBigTame σ) v z)
              ≤ ENNReal.ofReal (C_upper σ * (jacFn z * AN.floerEnergyDensity σ (a.line.line i) U_cyl
                  (mainCoordMap a.tree i φ 0 z).1 (mainCoordMap a.tree i φ 0 z).2 + jacFn z)) :=
                ENNReal.ofReal_le_ofReal hb
            _ = ENNReal.ofReal (C_upper σ) *
                  (ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z) +
                    ENNReal.ofReal (jacFn z)) := by
                rw [ENNReal.ofReal_mul (C_upper_pos σ).le,
                  ENNReal.ofReal_add (mul_nonneg hjac_nn hf_nn) hjac_nn,
                  ENNReal.ofReal_mul hjac_nn]
        calc GW.localEnergy (JBigTame σ) v U₁
            ≤ ∫⁻ z in U₁, ENNReal.ofReal (C_upper σ) *
                (ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z) +
                  ENNReal.ofReal (jacFn z)) :=
              setLIntegral_mono_ae' hU₁_open.measurableSet (Filter.Eventually.of_forall hpoint)
          _ = ENNReal.ofReal (C_upper σ) *
                ∫⁻ z in U₁, (ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z) +
                  ENNReal.ofReal (jacFn z)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (C_upper σ) *
                ((∫⁻ z in U₁, ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z)) +
                 (∫⁻ z in U₁, ENNReal.ofReal (jacFn z))) := by
              rw [lintegral_add_right' _ hjac_aem]
      -- Combine `U₁` and `U₂`
      calc GW.localEnergy (JBigTame σ) v U
          ≤ GW.localEnergy (JBigTame σ) v U₁ + GW.localEnergy (JBigTame σ) v U₂ := by
            rw [hU_union]; exact lintegral_union_le _ _ _
        _ = GW.localEnergy (JBigTame σ) v U₁ := by rw [hU₂_zero, add_zero]
        _ ≤ ENNReal.ofReal (C_upper σ) *
              ((∫⁻ z in U₁, ENNReal.ofReal (jacFn z) * f_dens (mainCoordMap a.tree i φ 0 z)) +
               (∫⁻ z in U₁, ENNReal.ofReal (jacFn z))) := hU₁_le
        _ ≤ ENNReal.ofReal (C_upper σ) * (floerEnergyOn σ a.toData S + ENNReal.ofReal ((2 * ε) ^ 2)) := by
            gcongr
            exact le_trans (lintegral_mono_set inter_subset_left) hjac_area
    · -- Bubble branch: exact equality, and `1 ≤ C_upper σ`
      rw [floerEnergyOn_bubble_eq σ a i s₀ θ hθ c hc hc_main U hU φ hφ hinj hs U hU.measurableSet Subset.rfl]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C_upper σ) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left _ _))
      calc GW.localEnergy (JBigTame σ) v U
          = 1 * GW.localEnergy (JBigTame σ) v U := (one_mul _).symm
        _ ≤ ENNReal.ofReal (C_upper σ) * GW.localEnergy (JBigTame σ) v U := by gcongr
        _ ≤ ENNReal.ofReal (C_upper σ) * (GW.localEnergy (JBigTame σ) v U + ENNReal.ofReal ((2 * ε) ^ 2)) := by
            gcongr; exact le_self_add

end MainChangeOfVars

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
end
