import Mathlib

/-!
# Local Poincaré lemma on a ball in `E`

For a smooth closed 2-form `om` on `Metric.ball y₀ r ⊆ E`, constructs the radial cone primitive
1-form `conePrimitive y₀ om : E → E →L[ℝ] ℝ` and its derivative `conePrimitiveDeriv y₀ om` using
`ℝ`-valued integrals along `Module.finBasis ℝ E`, avoiding nested operator-topology diamonds.
Proves `d(conePrimitive y₀ om) = om` and constructs the scalar cone potential `coneScalar` for
any `C¹` closed 1-form `α`.
-/

noncomputable section

open scoped Classical Topology ContDiff
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Convexity helper: for `y ∈ Metric.ball y₀ r` and `s ∈ [0, 1]`, `y₀ + s • (y - y₀)` lies in
`Metric.ball y₀ r`. -/
theorem mem_ball_cone {y₀ y : E} {r s : ℝ} (hy : y ∈ Metric.ball y₀ r) (hs : s ∈ Icc (0 : ℝ) 1) :
    y₀ + s • (y - y₀) ∈ Metric.ball y₀ r := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
  have h1 : s * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  linarith

/-- Parametric interval integral of a function continuous on `[a, b] × [c, d]` is continuous on `[a, b]`. -/
theorem continuousOn_intervalIntegral_of_continuousOn {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s => ∫ τ in c..d, F (s, τ)) (Icc a b) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  have h1 : ∀ s ∈ Icc a b, AEStronglyMeasurable (fun τ => F (s, τ)) (volume.restrict (Ioc c d)) :=
    fun s hs => ((hF.comp (continuousOn_const.prod continuousOn_id) fun τ hτ => ⟨hs, hτ⟩).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h2 : ∀ s ∈ Icc a b, ∀ᵐ τ ∂(volume.restrict (Ioc c d)), ‖F (s, τ)‖ ≤ C := fun s hs => by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun τ hτ => hC (s, τ) ⟨hs, Ioc_subset_Icc_self hτ⟩
  have h3 : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc c d)) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have h4 : ∀ᵐ τ ∂(volume.restrict (Ioc c d)), ContinuousOn (fun s => F (s, τ)) (Icc a b) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun τ hτ =>
      hF.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, Ioc_subset_Icc_self hτ⟩
  exact (MeasureTheory.continuousOn_of_dominated h1 h2 h3 h4).congr fun s _ =>
    intervalIntegral.integral_of_le hcd

/-- Cone primitive 1-form `λ(y)(ξ) = ∫₀¹ s · om(y₀ + s(y - y₀))(y - y₀) ξ ds`, constructed via
`Module.finBasis ℝ E`. -/
def conePrimitive (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] ℝ :=
  let bas := Module.finBasis ℝ E
  ∑ j : Fin (Module.finrank ℝ E),
    (∫ s in (0 : ℝ)..1, s * om (y₀ + s • (y - y₀)) (y - y₀) (bas j)) •
      (bas.coord j).toContinuousLinearMap

/-- Formal derivative of `conePrimitive y₀ om` at `y`, constructed via `Module.finBasis ℝ E`. -/
def conePrimitiveDeriv (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let bas := Module.finBasis ℝ E
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (∫ s in (0 : ℝ)..1,
      (s * s * fderiv ℝ om (y₀ + s • (y - y₀)) (bas i) (y - y₀) (bas j) +
        s * om (y₀ + s • (y - y₀)) (bas i) (bas j))) •
      ((bas.coord i).toContinuousLinearMap.smulRight (bas.coord j).toContinuousLinearMap)

omit [FiniteDimensional ℝ E] in
/-- Helper: `fderiv` of `z ↦ om z a b` at `z ∈ Metric.ball y₀ r` equals `fderiv ℝ om z · a b`. -/
theorem fderiv_twoForm_eval (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r)) {z : E} (hz : z ∈ Metric.ball y₀ r)
    (a b : E) :
    HasFDerivAt (fun w => om w a b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).comp (fderiv ℝ om z))) z := by
  have hdiff : DifferentiableAt ℝ om z :=
    (hom_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)
  have h1 : HasFDerivAt (fun w => om w a)
      ((om z).comp 0 + (fderiv ℝ om z).flip a) z :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) a z)
  have h2 : HasFDerivAt (fun w => om w a b)
      ((om z a).comp 0 + ((om z).comp 0 + (fderiv ℝ om z).flip a).flip b) z :=
    h1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) b z)
  convert h2 using 1
  ext ξ
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

omit [FiniteDimensional ℝ E] in
/-- Continuity of `(s, z) ↦ fderiv ℝ om (y₀ + s(z - y₀)) a b d` on `[0, 1] × Metric.ball y₀ r`. -/
theorem continuousOn_twoForm_eval (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r)) (a b : E) :
    ContinuousOn (fun z => om z a b) (Metric.ball y₀ r) ∧
    ContinuousOn (fun z => fderiv ℝ (fun w => om w a b) z) (Metric.ball y₀ r) := by
  have hcd : ContDiffOn ℝ ∞ (fun z => om z a b) (Metric.ball y₀ r) :=
    (hom_cd.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact ⟨hcd.continuousOn, hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_top)⟩

/-- Basis expansion for a continuous linear map `E →L[ℝ] ℝ`. -/
private theorem clm_expand_basis (L : E →L[ℝ] ℝ) (v : E) :
    L v = ∑ k : Fin (Module.finrank ℝ E), (Module.finBasis ℝ E).equivFun v k * L (Module.finBasis ℝ E k) := by
  let bas := Module.finBasis ℝ E
  conv_lhs => rw [← bas.sum_equivFun v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.map_smul, smul_eq_mul]

/-- Basis expansion for a continuous bilinear map `E →L[ℝ] E →L[ℝ] ℝ`. -/
private theorem bilin_expand_basis (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) :
    B a b = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).equivFun a i * (Module.finBasis ℝ E).equivFun b j) *
        B (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) := by
  let bas := Module.finBasis ℝ E
  conv_lhs => rw [← bas.sum_equivFun a]
  rw [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [clm_expand_basis (B (bas i)) b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Abstract differentiation under an interval integral on a ball, isolating `whnf` from basis sums. -/
private theorem hasFDerivAt_intervalIntegral_ball {y₀ y : E} {r : ℝ} (hy : y ∈ Metric.ball y₀ r)
    {F : ℝ → E → ℝ} {F' : ℝ → E → E →L[ℝ] ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r))
    (hF'_cont : ContinuousOn (fun p : ℝ × E => F' p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r))
    (hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball y₀ r, HasFDerivAt (F s) (F' s z) z) :
    HasFDerivAt (fun z => ∫ s in (0 : ℝ)..1, F s z) (∫ s in (0 : ℝ)..1, F' s y) y := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  let δ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hcb_sub : Metric.closedBall y δ ⊆ Metric.ball y₀ r :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y δ) :=
    isCompact_Icc.prod (isCompact_closedBall y δ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hF'_cont.mono (prod_mono Subset.rfl hcb_sub)))
  have hF_meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (fun s => F s z) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    rw [uIoc_of_le zero_le_one]
    exact ((hF_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hz⟩).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun s => F s y) volume 0 1 :=
    (hF_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hy⟩).intervalIntegrable_of_Icc
      zero_le_one
  have hF'_meas : AEStronglyMeasurable (fun s => F' s y) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((hF'_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hy⟩).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball y δ, ‖F' s z‖ ≤ C := by
    filter_upwards with s hs z hz
    rw [uIoc_of_le zero_le_one] at hs
    have h := hC (s, z) ⟨Ioc_subset_Icc_self hs, Metric.ball_subset_closedBall hz⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  have hdiff_ae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball y δ,
      HasFDerivAt (F s) (F' s z) z := by
    filter_upwards with s hs z hz
    rw [uIoc_of_le zero_le_one] at hs
    exact hF_deriv s (Ioc_subset_Icc_self hs) z (hcb_sub (Metric.ball_subset_closedBall hz))
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    hδ_pos hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff_ae

/-- Scalar coordinate differentiability for `conePrimitive y₀ om`. -/
theorem hasFDerivAt_conePrimitive_coord (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r)) (b : E) :
    let bas := Module.finBasis ℝ E
    let F : ℝ → E → ℝ := fun s z => s * om (y₀ + s • (z - y₀)) (z - y₀) b
    (∀ y ∈ Metric.ball y₀ r, HasFDerivAt (fun z => ∫ s in (0 : ℝ)..1, F s z)
      (∑ i : Fin (Module.finrank ℝ E),
        (∫ s in (0 : ℝ)..1,
          (s * s * fderiv ℝ om (y₀ + s • (y - y₀)) (bas i) (y - y₀) b +
            s * om (y₀ + s • (y - y₀)) (bas i) b)) • (bas.coord i).toContinuousLinearMap) y) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      ContinuousOn (fun z => ∫ s in (0 : ℝ)..1,
        (s * s * fderiv ℝ om (y₀ + s • (z - y₀)) (bas i) (z - y₀) b +
          s * om (y₀ + s • (z - y₀)) (bas i) b)) (Metric.ball y₀ r) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let bas := Module.finBasis ℝ E
  let F : ℝ → E → ℝ := fun s z => s * om (y₀ + s • (z - y₀)) (z - y₀) b
  let coeff : Fin (Module.finrank ℝ E) → ℝ → E → ℝ := fun i s z =>
    s * s * fderiv ℝ om (y₀ + s • (z - y₀)) (bas i) (z - y₀) b +
    s * om (y₀ + s • (z - y₀)) (bas i) b
  let F' : ℝ → E → E →L[ℝ] ℝ := fun s z =>
    ∑ i : Fin (Module.finrank ℝ E), coeff i s z • (bas.coord i).toContinuousLinearMap
  have hcone : ContinuousOn (fun p : ℝ × E => y₀ + p.1 • (p.2 - y₀))
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) :=
    continuousOn_const.add (continuousOn_fst.smul (continuousOn_snd.sub continuousOn_const))
  have hcone_mem : MapsTo (fun p : ℝ × E => y₀ + p.1 • (p.2 - y₀))
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) (Metric.ball y₀ r) :=
    fun p hp => mem_ball_cone hp.2 hp.1
  have hcoeff_cont : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => coeff i p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) := by
    intro i
    have hsum_eq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r,
        coeff i p.1 p.2 =
        (∑ k : Fin (Module.finrank ℝ E),
          p.1 * p.1 * bas.equivFun (p.2 - y₀) k *
            fderiv ℝ (fun w => om w (bas k) b) (y₀ + p.1 • (p.2 - y₀)) (bas i)) +
        p.1 * om (y₀ + p.1 • (p.2 - y₀)) (bas i) b := by
      intro p hp
      have hpt := hcone_mem hp
      have h1 : fderiv ℝ om (y₀ + p.1 • (p.2 - y₀)) (bas i) (p.2 - y₀) b =
          ∑ k : Fin (Module.finrank ℝ E), bas.equivFun (p.2 - y₀) k *
            fderiv ℝ (fun w => om w (bas k) b) (y₀ + p.1 • (p.2 - y₀)) (bas i) := by
        let L : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ om (y₀ + p.1 • (p.2 - y₀)) (bas i))
        change L (p.2 - y₀) = _
        rw [clm_expand_basis L (p.2 - y₀)]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [(fderiv_twoForm_eval y₀ om hom_cd hpt (bas k) b).fderiv]
        rfl
      dsimp only [coeff]
      rw [h1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    refine ContinuousOn.congr ?_ hsum_eq
    refine (continuousOn_finset_sum _ fun k _ => ?_).add
      (continuousOn_fst.mul ((continuousOn_twoForm_eval y₀ om hom_cd (bas i) b).1.comp hcone hcone_mem))
    have hfd_k := (continuousOn_twoForm_eval y₀ om hom_cd (bas k) b).2.comp hcone hcone_mem
    have hcoord_k : ContinuousOn (fun p : ℝ × E => bas.equivFun (p.2 - y₀) k)
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) :=
      (bas.coord k).toContinuousLinearMap.continuous.comp_continuousOn
        (continuousOn_snd.sub continuousOn_const)
    exact ((continuousOn_fst.mul continuousOn_fst).mul hcoord_k).mul
      ((ContinuousLinearMap.apply ℝ ℝ (bas i)).continuous.comp_continuousOn hfd_k)
  have hF_cont : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) := by
    have heq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r,
        F p.1 p.2 = ∑ k : Fin (Module.finrank ℝ E),
          p.1 * bas.equivFun (p.2 - y₀) k * om (y₀ + p.1 • (p.2 - y₀)) (bas k) b := by
      intro p _
      dsimp only [F]
      let L : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (om (y₀ + p.1 • (p.2 - y₀)))
      change p.1 * L (p.2 - y₀) = _
      rw [clm_expand_basis L (p.2 - y₀), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [L]; ring
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_finset_sum _ fun k _ => ?_
    have hcoord_k : ContinuousOn (fun p : ℝ × E => bas.equivFun (p.2 - y₀) k)
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) :=
      (bas.coord k).toContinuousLinearMap.continuous.comp_continuousOn
        (continuousOn_snd.sub continuousOn_const)
    exact (continuousOn_fst.mul hcoord_k).mul
      ((continuousOn_twoForm_eval y₀ om hom_cd (bas k) b).1.comp hcone hcone_mem)
  have hF'_cont : ContinuousOn (fun p : ℝ × E => F' p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r) :=
    continuousOn_finset_sum _ fun i _ => (hcoeff_cont i).smul continuousOn_const
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball y₀ r, HasFDerivAt (F s) (F' s z) z := by
    intro s hs z hz
    have hpt := mem_ball_cone hz hs
    have hlin : HasFDerivAt (fun w : E => y₀ + s • (w - y₀)) (s • ContinuousLinearMap.id ℝ E) z := by
      simpa using (((hasFDerivAt_id z).sub_const y₀).const_smul s).const_add y₀
    have hterm : ∀ k : Fin (Module.finrank ℝ E),
        HasFDerivAt (fun w : E => s * bas.equivFun (w - y₀) k * om (y₀ + s • (w - y₀)) (bas k) b)
          (s • (bas.equivFun (z - y₀) k •
            ((ContinuousLinearMap.apply ℝ ℝ b).comp
              ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (bas k)).comp (fderiv ℝ om (y₀ + s • (z - y₀))))).comp
              (s • ContinuousLinearMap.id ℝ E) +
            om (y₀ + s • (z - y₀)) (bas k) b • (bas.coord k).toContinuousLinearMap)) z := by
      intro k
      have hc1 : HasFDerivAt (fun w : E => bas.equivFun (w - y₀) k) (bas.coord k).toContinuousLinearMap z := by
        simpa [Function.comp_def] using (bas.coord k).toContinuousLinearMap.hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y₀)
      have hc2 : HasFDerivAt (fun w : E => om (y₀ + s • (w - y₀)) (bas k) b)
          (((ContinuousLinearMap.apply ℝ ℝ b).comp
            ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (bas k)).comp (fderiv ℝ om (y₀ + s • (z - y₀))))).comp
            (s • ContinuousLinearMap.id ℝ E)) z := by
        simpa [Function.comp_def] using (fderiv_twoForm_eval y₀ om hom_cd hpt (bas k) b).comp z hlin
      have hmul := (hc1.const_mul s).mul hc2
      convert hmul using 1
      ext ξ
      simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => hterm k
    have hfun_eq : (fun w : E => ∑ k : Fin (Module.finrank ℝ E),
        s * bas.equivFun (w - y₀) k * om (y₀ + s • (w - y₀)) (bas k) b) = F s := by
      funext w
      dsimp only [F]
      let L : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (om (y₀ + s • (w - y₀)))
      change _ = s * L (w - y₀)
      rw [clm_expand_basis L (w - y₀), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [L]; ring
    rw [hfun_eq] at hsum
    convert hsum using 1
    ext ξ
    have hL : F' s z ξ =
        s * s * fderiv ℝ om (y₀ + s • (z - y₀)) ξ (z - y₀) b + s * om (y₀ + s • (z - y₀)) ξ b := by
      dsimp only [F', coeff]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      let L1 : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (z - y₀)).comp (fderiv ℝ om (y₀ + s • (z - y₀))))
      let L2 : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (om (y₀ + s • (z - y₀)))
      change _ = s * s * L1 ξ + s * L2 ξ
      rw [clm_expand_basis L1 ξ, clm_expand_basis L2 ξ, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L1, L2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        LinearMap.coe_toContinuousLinearMap']
      change (s * s * (((fderiv ℝ om (y₀ + s • (z - y₀))) (bas i)) (z - y₀)) b +
        s * ((om (y₀ + s • (z - y₀))) (bas i)) b) * bas.equivFun ξ i = _
      ring
    let L1' : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ om (y₀ + s • (z - y₀)) ξ)
    let L2' : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp (om (y₀ + s • (z - y₀)))
    have hL1' : fderiv ℝ om (y₀ + s • (z - y₀)) ξ (z - y₀) b =
        ∑ k : Fin (Module.finrank ℝ E), bas.equivFun (z - y₀) k * fderiv ℝ om (y₀ + s • (z - y₀)) ξ (bas k) b :=
      clm_expand_basis L1' (z - y₀)
    have hL2' : om (y₀ + s • (z - y₀)) ξ b =
        ∑ k : Fin (Module.finrank ℝ E), bas.equivFun ξ k * om (y₀ + s • (z - y₀)) (bas k) b :=
      clm_expand_basis L2' ξ
    rw [hL, hL1', hL2', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', _root_.map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = s * (bas.equivFun (z - y₀) k * (s * (((fderiv ℝ om (y₀ + s • (z - y₀))) ξ) (bas k)) b) +
      ((om (y₀ + s • (z - y₀))) (bas k)) b * bas.equivFun ξ k)
    ring
  constructor
  · intro y hy
    have hfd := hasFDerivAt_intervalIntegral_ball hy hF_cont hF'_cont hF_deriv
    have hint_F' : (∫ s in (0 : ℝ)..1, F' s y) =
        ∑ i : Fin (Module.finrank ℝ E),
          (∫ s in (0 : ℝ)..1, coeff i s y) • (bas.coord i).toContinuousLinearMap := by
      ext ξ
      have hiF' : IntervalIntegrable (fun s => F' s y) volume 0 1 :=
        (hF'_cont.comp (continuousOn_id.prod continuousOn_const)
          fun s hs => ⟨hs, hy⟩).intervalIntegrable_of_Icc zero_le_one
      have hev := (ContinuousLinearMap.apply ℝ ℝ ξ).intervalIntegral_comp_comm hiF'
      change (ContinuousLinearMap.apply ℝ ℝ ξ) (∫ s in (0 : ℝ)..1, F' s y) = _
      rw [← hev]
      simp only [F', ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_mul_const _ _
      · intro i _
        exact (((hcoeff_cont i).comp (continuousOn_id.prod continuousOn_const)
          fun s hs => ⟨hs, hy⟩).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    rwa [hint_F'] at hfd
  · intro i y hy
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    let δ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have hcb_sub : Metric.closedBall y δ ⊆ Metric.ball y₀ r :=
      (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y δ) :=
      isCompact_Icc.prod (isCompact_closedBall y δ)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hcoeff_cont i).mono (prod_mono Subset.rfl hcb_sub))
    have hcont_at : ContinuousAt (fun z => ∫ s in (0 : ℝ)..1, coeff i s z) y := by
      refine ContinuousOn.continuousAt ?_ (Metric.closedBall_mem_nhds y hδ_pos)
      have h1 : ∀ z ∈ Metric.closedBall y δ,
          AEStronglyMeasurable (fun s => coeff i s z) (volume.restrict (Ioc 0 1)) := fun z hz =>
        (((hcoeff_cont i).comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hcb_sub hz⟩).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have h2 : ∀ z ∈ Metric.closedBall y δ, ∀ᵐ s ∂(volume.restrict (Ioc 0 1)), ‖coeff i s z‖ ≤ C :=
        fun z hz => by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun s hs => hC (s, z) ⟨Ioc_subset_Icc_self hs, hz⟩
      have h3 : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
      have h4 : ∀ᵐ s ∂(volume.restrict (Ioc 0 1)),
          ContinuousOn (fun z => coeff i s z) (Metric.closedBall y δ) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs =>
          (hcoeff_cont i).comp (continuousOn_const.prod continuousOn_id)
            fun z hz => ⟨Ioc_subset_Icc_self hs, hcb_sub hz⟩
      exact (MeasureTheory.continuousOn_of_dominated h1 h2 h3 h4).congr fun z _ =>
        intervalIntegral.integral_of_le zero_le_one
    exact hcont_at.continuousWithinAt

/-- Differentiability and continuity of `conePrimitive y₀ om` on `Metric.ball y₀ r`. -/
theorem hasFDerivAt_conePrimitive (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r)) :
    (∀ y ∈ Metric.ball y₀ r, HasFDerivAt (conePrimitive y₀ om) (conePrimitiveDeriv y₀ om y) y) ∧
    ContinuousOn (conePrimitiveDeriv y₀ om) (Metric.ball y₀ r) := by
  let bas := Module.finBasis ℝ E
  constructor
  · intro y hy
    have hterm : ∀ j : Fin (Module.finrank ℝ E),
        HasFDerivAt
          (fun z => (∫ s in (0 : ℝ)..1, s * om (y₀ + s • (z - y₀)) (z - y₀) (bas j)) •
            (bas.coord j).toContinuousLinearMap)
          (∑ i : Fin (Module.finrank ℝ E),
            (∫ s in (0 : ℝ)..1,
              (s * s * fderiv ℝ om (y₀ + s • (y - y₀)) (bas i) (y - y₀) (bas j) +
                s * om (y₀ + s • (y - y₀)) (bas i) (bas j))) •
              ((bas.coord i).toContinuousLinearMap.smulRight (bas.coord j).toContinuousLinearMap)) y := by
      intro j
      have hfd := (hasFDerivAt_conePrimitive_coord y₀ om hom_cd (bas j)).1 y hy
      have hsm := hfd.smul_const (bas.coord j).toContinuousLinearMap
      convert hsm using 1
      ext ξ η
      simp [ContinuousLinearMap.coe_sum', ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [bas]
      ring
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => hterm j
    convert hsum using 1
    dsimp only [conePrimitiveDeriv]
    rw [Finset.sum_comm]
  · dsimp only [conePrimitiveDeriv]
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    exact ((hasFDerivAt_conePrimitive_coord y₀ om hom_cd (bas j)).2 i).smul continuousOn_const

/-- Exterior derivative identity `d(conePrimitive y₀ om) = om` on `Metric.ball y₀ r`. -/
theorem conePrimitive_extDeriv (y₀ : E) (om : E → E →L[ℝ] E →L[ℝ] ℝ) {r : ℝ}
    (hom_cd : ContDiffOn ℝ ∞ om (Metric.ball y₀ r))
    (hom_skew : ∀ y ∈ Metric.ball y₀ r, ∀ u v, om y u v = -om y v u)
    (hom_closed : ∀ y ∈ Metric.ball y₀ r, ∀ u v w,
      fderiv ℝ om y u v w + fderiv ℝ om y v w u + fderiv ℝ om y w u v = 0)
    {y : E} (hy : y ∈ Metric.ball y₀ r) (ξ η : E) :
    conePrimitiveDeriv y₀ om y ξ η - conePrimitiveDeriv y₀ om y η ξ = om y ξ η := by
  let bas := Module.finBasis ℝ E
  let F' : ℝ → E → E → ℝ := fun s a b =>
    s * s * fderiv ℝ om (y₀ + s • (y - y₀)) a (y - y₀) b + s * om (y₀ + s • (y - y₀)) a b
  have hF'_cont : ∀ a b : E, ContinuousOn (fun s => F' s a b) (Icc 0 1) := by
    intro a b
    have hcone : ContinuousOn (fun s : ℝ => y₀ + s • (y - y₀)) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_id.smul continuousOn_const)
    have hcone_mem : MapsTo (fun s : ℝ => y₀ + s • (y - y₀)) (Icc 0 1) (Metric.ball y₀ r) :=
      fun s hs => mem_ball_cone hy hs
    have h1 : ContinuousOn (fun s : ℝ => fderiv ℝ om (y₀ + s • (y - y₀)) a (y - y₀) b) (Icc 0 1) := by
      have hfd := (continuousOn_twoForm_eval y₀ om hom_cd (y - y₀) b).2.comp hcone hcone_mem
      refine ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn hfd).congr fun s hs => ?_
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      rw [(fderiv_twoForm_eval y₀ om hom_cd (hcone_mem hs) (y - y₀) b).fderiv]
      rfl
    exact ((continuousOn_id.mul continuousOn_id).mul h1).add
      (continuousOn_id.mul ((continuousOn_twoForm_eval y₀ om hom_cd a b).1.comp hcone hcone_mem))
  have heval : ∀ a b : E, conePrimitiveDeriv y₀ om y a b = ∫ s in (0 : ℝ)..1, F' s a b := by
    intro a b
    dsimp only [conePrimitiveDeriv]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have h1 : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (∫ s in (0 : ℝ)..1, F' s (bas i) (bas j)) * (bas.coord i a * bas.coord j b)) =
        ∫ s in (0 : ℝ)..1, ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          F' s (bas i) (bas j) * (bas.coord i a * bas.coord j b) := by
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun j _ => (intervalIntegral.integral_mul_const _ _).symm
        · intro j _
          exact ((hF'_cont (bas i) (bas j)).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
      · intro i _
        exact (continuousOn_finset_sum _ fun j _ =>
          (hF'_cont (bas i) (bas j)).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have h2 : ∀ s : ℝ, (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        F' s (bas i) (bas j) * (bas.coord i a * bas.coord j b)) = F' s a b := by
      intro s
      dsimp only [F']
      let B1 : E →L[ℝ] E →L[ℝ] ℝ := (fderiv ℝ om (y₀ + s • (y - y₀))).flip (y - y₀)
      let B2 : E →L[ℝ] E →L[ℝ] ℝ := om (y₀ + s • (y - y₀))
      change _ = s * s * B1 a b + s * B2 a b
      rw [bilin_expand_basis B1 a b, bilin_expand_basis B2 a b, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : bas.coord i a = bas.equivFun a i := rfl
      have hj : bas.coord j b = bas.equivFun b j := rfl
      dsimp only [B1, B2, ContinuousLinearMap.flip_apply]
      rw [hi, hj]; ring
    have h3 : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (∫ s in (0 : ℝ)..1, F' s (bas i) (bas j)) * (bas.coord i a * bas.coord j b)) =
        ∫ s in (0 : ℝ)..1, F' s a b := by
      rw [h1]; congr 1; funext s; exact h2 s
    exact h3
  rw [heval ξ η, heval η ξ,
    ← intervalIntegral.integral_sub ((hF'_cont ξ η).intervalIntegrable_of_Icc zero_le_one)
      ((hF'_cont η ξ).intervalIntegrable_of_Icc zero_le_one)]
  let g : ℝ → ℝ := fun s => (s * s) * om (y₀ + s • (y - y₀)) ξ η
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt g (F' s ξ η - F' s η ξ) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hpt : y₀ + s • (y - y₀) ∈ Metric.ball y₀ r := mem_ball_cone hy hs
    have hpath : HasDerivAt (fun t : ℝ => y₀ + t • (y - y₀)) (y - y₀) s := by
      simpa using ((hasDerivAt_id s).smul_const (y - y₀)).const_add y₀
    have hom_ev : HasDerivAt (fun t : ℝ => om (y₀ + t • (y - y₀)) ξ η)
        (fderiv ℝ om (y₀ + s • (y - y₀)) (y - y₀) ξ η) s := by
      simpa [Function.comp_def] using (fderiv_twoForm_eval y₀ om hom_cd hpt ξ η).comp_hasDerivAt s hpath
    have hsq : HasDerivAt (fun t : ℝ => t * t) (2 * s) s := by
      have h := (hasDerivAt_id s).mul (hasDerivAt_id s)
      convert h using 1; simp [id]; ring
    have hg := hsq.mul hom_ev
    have hcl := hom_closed (y₀ + s • (y - y₀)) hpt (y - y₀) ξ η
    have hsk_om : om (y₀ + s • (y - y₀)) η ξ = -om (y₀ + s • (y - y₀)) ξ η :=
      hom_skew _ hpt η ξ
    have hsk_d : fderiv ℝ om (y₀ + s • (y - y₀)) ξ η (y - y₀) =
        -fderiv ℝ om (y₀ + s • (y - y₀)) ξ (y - y₀) η := by
      have hev : (fun z => om z η (y - y₀)) =ᶠ[𝓝 (y₀ + s • (y - y₀))]
          (fun z => -(om z (y - y₀) η)) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hpt) fun z hz => hom_skew z hz η (y - y₀)
      have hL := fderiv_twoForm_eval y₀ om hom_cd hpt η (y - y₀)
      have hR := (fderiv_twoForm_eval y₀ om hom_cd hpt (y - y₀) η).neg
      have hu := (hL.congr_of_eventuallyEq hev.symm).unique hR
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : E →L[ℝ] ℝ => L ξ) hu
    have hcl' : fderiv ℝ om (y₀ + s • (y - y₀)) (y - y₀) ξ η =
        fderiv ℝ om (y₀ + s • (y - y₀)) ξ (y - y₀) η -
        fderiv ℝ om (y₀ + s • (y - y₀)) η (y - y₀) ξ := by linarith
    refine hg.congr_deriv ?_
    dsimp only [F']
    rw [hcl', hsk_om]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hF'_cont ξ η).sub (hF'_cont η ξ)).intervalIntegrable_of_Icc zero_le_one)
  rw [hftc]
  simp [g]

/-- Scalar cone potential `f(y) = ∫₀¹ α(y₀ + s(y - y₀))(y - y₀) ds` for a closed 1-form `α`. -/
def coneScalar (y₀ : E) (α : E → E →L[ℝ] ℝ) (y : E) : ℝ :=
  ∫ s in (0 : ℝ)..1, α (y₀ + s • (y - y₀)) (y - y₀)

omit [FiniteDimensional ℝ E] in
theorem coneScalar_center (y₀ : E) (α : E → E →L[ℝ] ℝ) : coneScalar y₀ α y₀ = 0 := by
  simp [coneScalar]

/-- If `α` is `C¹` and closed (`dα = 0`) on `Metric.ball y₀ r₁`, then `HasFDerivAt (coneScalar y₀ α) (α y) y`. -/
theorem hasFDerivAt_coneScalar (y₀ : E) (α : E → E →L[ℝ] ℝ) (α' : E → E →L[ℝ] E →L[ℝ] ℝ) {r₁ : ℝ}
    (hα_diff : ∀ y ∈ Metric.ball y₀ r₁, HasFDerivAt α (α' y) y)
    (hα'_cont : ContinuousOn α' (Metric.ball y₀ r₁))
    (hα_closed : ∀ y ∈ Metric.ball y₀ r₁, ∀ ξ η, α' y ξ η = α' y η ξ)
    {y : E} (hy : y ∈ Metric.ball y₀ r₁) :
    HasFDerivAt (coneScalar y₀ α) (α y) y := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hα_cont : ContinuousOn α (Metric.ball y₀ r₁) :=
    fun z hz => (hα_diff z hz).continuousAt.continuousWithinAt
  let G : ℝ → E → ℝ := fun s z => α (y₀ + s • (z - y₀)) (z - y₀)
  let G' : ℝ → E → E →L[ℝ] ℝ := fun s z =>
    s • ((α' (y₀ + s • (z - y₀))).flip (z - y₀)) + α (y₀ + s • (z - y₀))
  have hG_hasDeriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball y₀ r₁,
      HasFDerivAt (G s) (G' s z) z := by
    intro s hs z hz
    have hpt := mem_ball_cone hz hs
    have hlin : HasFDerivAt (fun w : E => y₀ + s • (w - y₀)) (s • ContinuousLinearMap.id ℝ E) z := by
      simpa using (((hasFDerivAt_id z).sub_const y₀).const_smul s).const_add y₀
    have hcomp : HasFDerivAt (fun w : E => α (y₀ + s • (w - y₀))) (s • α' (y₀ + s • (z - y₀))) z := by
      convert (hα_diff _ hpt).comp z hlin using 1
      ext ξ η; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
    have happ := hcomp.clm_apply ((hasFDerivAt_id z).sub_const y₀)
    convert happ using 1
    ext ξ
    simp [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hG'_cont : ContinuousOn (fun p : ℝ × E => G' p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r₁) := by
    have hcone : ContinuousOn (fun p : ℝ × E => y₀ + p.1 • (p.2 - y₀))
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r₁) :=
      continuousOn_const.add (continuousOn_fst.smul (continuousOn_snd.sub continuousOn_const))
    have hcone_mem : MapsTo (fun p : ℝ × E => y₀ + p.1 • (p.2 - y₀))
        (Icc (0 : ℝ) 1 ×ˢ Metric.ball y₀ r₁) (Metric.ball y₀ r₁) :=
      fun p hp => mem_ball_cone hp.2 hp.1
    have hflip : Continuous (fun L : E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
    exact (continuousOn_fst.smul
      ((hflip.comp_continuousOn (hα'_cont.comp hcone hcone_mem)).clm_apply
        (continuousOn_snd.sub continuousOn_const))).add (hα_cont.comp hcone hcone_mem)
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  let δ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hcb_sub : Metric.closedBall y δ ⊆ Metric.ball y₀ r₁ :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y δ) :=
    isCompact_Icc.prod (isCompact_closedBall y δ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn (hG'_cont.mono (prod_mono Subset.rfl hcb_sub)))
  have hG_meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (fun s => G s z) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have hcz : ContinuousOn (fun s => G s z) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (z - y₀)).continuous.comp_continuousOn
        (hα_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
          fun s hs => mem_ball_cone hz hs)
    rw [uIoc_of_le zero_le_one]
    exact (hcz.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hG_int : IntervalIntegrable (fun s => G s y) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ (y - y₀)).continuous.comp_continuousOn
      (hα_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
        fun s hs => mem_ball_cone hy hs)).intervalIntegrable_of_Icc zero_le_one
  have hG'_meas : AEStronglyMeasurable (fun s => G' s y) (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact ((hG'_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hy⟩).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball y δ, ‖G' s z‖ ≤ C := by
    filter_upwards with s hs z hz
    rw [uIoc_of_le zero_le_one] at hs
    have h := hC (s, z) ⟨Ioc_subset_Icc_self hs, Metric.ball_subset_closedBall hz⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  have hdiff_ae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball y δ,
      HasFDerivAt (G s) (G' s z) z := by
    filter_upwards with s hs z hz
    rw [uIoc_of_le zero_le_one] at hs
    exact hG_hasDeriv s (Ioc_subset_Icc_self hs) z (hcb_sub (Metric.ball_subset_closedBall hz))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    hδ_pos hG_meas hG_int hG'_meas hbound intervalIntegrable_const hdiff_ae
  have heq : (∫ s in (0 : ℝ)..1, G' s y) = α y := by
    ext ξ
    have hint_G' : IntervalIntegrable (fun s => G' s y) volume 0 1 :=
      (hG'_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hy⟩).intervalIntegrable_of_Icc
        zero_le_one
    have heval := (ContinuousLinearMap.apply ℝ ℝ ξ).intervalIntegral_comp_comm hint_G'
    change (ContinuousLinearMap.apply ℝ ℝ ξ) (∫ s in (0 : ℝ)..1, G' s y) = _
    rw [← heval]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t * α (y₀ + t • (y - y₀)) ξ) (G' s y ξ) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hpt := mem_ball_cone hy hs
      have hpath : HasDerivAt (fun t : ℝ => y₀ + t • (y - y₀)) (y - y₀) s := by
        simpa using ((hasDerivAt_id s).smul_const (y - y₀)).const_add y₀
      have hα_ev : HasDerivAt (fun t : ℝ => α (y₀ + t • (y - y₀)) ξ)
          (α' (y₀ + s • (y - y₀)) (y - y₀) ξ) s := by
        have h1 := (hα_diff _ hpt).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := E) ξ _)
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
          h1.comp_hasDerivAt s hpath
      have hmul := (hasDerivAt_id s).mul hα_ev
      refine hmul.congr_deriv ?_
      have hsym := hα_closed _ hpt ξ (y - y₀)
      simp only [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, one_mul, id_eq]
      rw [hsym]
      ring
    have hint_ev : IntervalIntegrable (fun s => G' s y ξ) volume 0 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ ξ).continuous.comp_continuousOn
        (hG'_cont.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hy⟩)).intervalIntegrable_of_Icc
        zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ev
    simpa using hftc
  rwa [heq] at hfd

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
