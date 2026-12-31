import Mathlib

/-!
# Smooth Hadamard Factorization on Product Neighborhoods

Provides first- and second-order smooth Hadamard factorizations
`f (u, v) - f (u, 0) = ∑ i, P i (u, v) * v i` and
`f (u, v) - f (u, 0) - D₂ f (u, 0) v = ∑ i, ∑ j, Q i j (u, v) * v j * v i`
for `C^∞` scalar functions on `U₁ ×ˢ Metric.ball 0 r`.
-/

noncomputable section

open scoped ContDiff Topology Interval
open MeasureTheory Filter Set Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 1200000

private lemma exists_ball_prod_Icc_subset {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {W : Set (H × ℝ)} (hW : IsOpen W) {x : H} (hx : ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall x ε ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
  have hsub : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    change y ∈ ({x} : Set H) at hy
    rw [mem_singleton_iff.mp hy]
    exact hx s hs
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open hW hsub
  refine ⟨δ / 2, half_pos hδ, fun p hp => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(x, p.2), ⟨rfl, hp.2⟩, ?_⟩
  have hdist : dist p (x, p.2) = dist p.1 x := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [hdist]
  exact lt_of_le_of_lt (mem_closedBall.mp hp.1) (half_lt_self hδ)

private theorem smoothIntegralOnNat (k : ℕ) {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set H} (hU : IsOpen U) {W : Set (H × ℝ)}
    (hW : IsOpen W) (hUW : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ W)
    (F : H → ℝ → E) (hF : ContDiffOn ℝ (k : WithTop ℕ∞) (Function.uncurry F) W) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => ∫ s in (0 : ℝ)..1, F x s) U := by
  induction k generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := exists_ball_prod_Icc_subset hW (hUW x hx)
    have hcontW : ContinuousOn (Function.uncurry F) W := hF.continuousOn
    have hcontB : ContinuousOn (Function.uncurry F) (closedBall x ε ×ˢ Icc (0 : ℝ) 1) :=
      hcontW.mono hball
    obtain ⟨C, hC⟩ := (isCompact_closedBall x ε |>.prod isCompact_Icc).exists_bound_of_continuousOn
      hcontB
    have hCnn : 0 ≤ C := by
      have h0 := hC (x, 0) ⟨mem_closedBall_self hε.le, left_mem_Icc.mpr zero_le_one⟩
      exact le_trans (norm_nonneg _) h0
    have hca : ContinuousAt (fun y => ∫ s in (0 : ℝ)..1, F y s) x := by
      simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ ?_ ?_
      · filter_upwards [ball_mem_nhds x hε] with y hy
        have hsec : ContinuousOn (F y) (Icc (0 : ℝ) 1) :=
          hcontB.comp (continuousOn_const.prod continuousOn_id) fun s hs =>
            ⟨ball_subset_closedBall hy, hs⟩
        exact (hsec.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ball_mem_nhds x hε] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hC (y, s) ⟨ball_subset_closedBall hy, Ioc_subset_Icc_self hs⟩
      · exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hca_s : ContinuousAt (fun y => F y s) x :=
          (hcontW.continuousAt (hW.mem_nhds (hUW x hx s (Ioc_subset_Icc_self hs)))).comp
            (f := fun y : H => (y, s)) (continuousAt_id.prod continuousAt_const)
        exact hca_s
    exact hca.continuousWithinAt
  | succ k ih =>
    have hs : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry F) W := by
      simpa only [Nat.cast_succ] using hF
    let G : H → ℝ → H →L[ℝ] E := fun x s => fderiv ℝ (fun z => F z s) x
    have hG : ContDiffOn ℝ (k : WithTop ℕ∞) (Function.uncurry G) W := by
      have hfd : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ (Function.uncurry F)) W :=
        hs.fderiv_of_isOpen hW (by simp)
      have hcomp : ContDiffOn ℝ (k : WithTop ℕ∞)
          (fun p : H × ℝ => (fderiv ℝ (Function.uncurry F) p).comp
            (ContinuousLinearMap.inl ℝ H ℝ)) W :=
        ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)).contDiff.comp_contDiffOn hfd
      refine hcomp.congr fun p hp => ?_
      have hda : DifferentiableAt ℝ (Function.uncurry F) p :=
        (hs.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
      have hinl : HasFDerivAt (fun z : H => (z, p.2)) (ContinuousLinearMap.inl ℝ H ℝ) p.1 :=
        (hasFDerivAt_id p.1).prod (hasFDerivAt_const p.2 p.1)
      have hc := hda.hasFDerivAt.comp p.1 hinl
      exact hc.fderiv
    have hder : ∀ x ∈ U, HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, F y s)
        (∫ s in (0 : ℝ)..1, G x s) x := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := exists_ball_prod_Icc_subset hW (hUW x hx)
      have hcontF : ContinuousOn (Function.uncurry F) (closedBall x ε ×ˢ Icc (0 : ℝ) 1) :=
        hs.continuousOn.mono hball
      have hcontG : ContinuousOn (Function.uncurry G) (closedBall x ε ×ˢ Icc (0 : ℝ) 1) :=
        hG.continuousOn.mono hball
      obtain ⟨C, hC⟩ := (isCompact_closedBall x ε |>.prod isCompact_Icc).exists_bound_of_continuousOn
        hcontG
      have hsecF : ∀ y ∈ ball x ε, ContinuousOn (F y) (Icc (0 : ℝ) 1) := fun y hy =>
        hcontF.comp (continuousOn_const.prod continuousOn_id) fun s hs =>
          ⟨ball_subset_closedBall hy, hs⟩
      have hsecG : ContinuousOn (G x) (Icc (0 : ℝ) 1) :=
        hcontG.comp (continuousOn_const.prod continuousOn_id) fun s hs =>
          ⟨mem_closedBall_self hε.le, hs⟩
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (ε := ε) (bound := fun _ => C) hε
      · filter_upwards [ball_mem_nhds x hε] with y hy
        exact ((hsecF y hy).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc
      · exact (hsecF x (mem_ball_self hε)).intervalIntegrable_of_Icc zero_le_one
      · exact (hsecG.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs' y hy
        rw [uIoc_of_le zero_le_one] at hs'
        exact hC (y, s) ⟨ball_subset_closedBall hy, Ioc_subset_Icc_self hs'⟩
      · exact intervalIntegrable_const
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs' y hy
        rw [uIoc_of_le zero_le_one] at hs'
        have hmemW : (y, s) ∈ W := hball ⟨ball_subset_closedBall hy, Ioc_subset_Icc_self hs'⟩
        have hda : DifferentiableAt ℝ (Function.uncurry F) (y, s) :=
          (hs.contDiffAt (hW.mem_nhds hmemW)).differentiableAt (by simp)
        have hd : DifferentiableAt ℝ (fun z => F z s) y :=
          hda.comp y (f := fun z : H => (z, s)) (differentiableAt_id.prod (differentiableAt_const s))
        exact hd.hasFDerivAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcongr : EqOn (fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, F y s))
        (fun x => ∫ s in (0 : ℝ)..1, G x s) U := fun x hx => (hder x hx).fderiv
    exact (ih G hG).congr hcongr

theorem smoothIntegralOn {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set H} (hU : IsOpen U) {W : Set (H × ℝ)}
    (hW : IsOpen W) (hUW : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ W)
    (F : H → ℝ → E) (hF : ContDiffOn ℝ ∞ (Function.uncurry F) W) :
    ContDiffOn ℝ ∞ (fun x => ∫ s in (0 : ℝ)..1, F x s) U :=
  contDiffOn_infty.mpr fun k =>
    smoothIntegralOnNat k hU hW hUW F (contDiffOn_infty.mp hF k)

/-- First-order smooth Hadamard factorization on `U₁ ×ˢ Metric.ball 0 r`. -/
theorem hadamard_first {d : ℕ} {U₁ : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) {r : ℝ} (hr : 0 < r)
    {f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U₁ ×ˢ ball 0 r)) :
    ∃ P : Fin d → (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (P i) (U₁ ×ˢ ball 0 r)) ∧
      (∀ u ∈ U₁, ∀ v ∈ ball 0 r, f (u, v) - f (u, 0) = ∑ i, P i (u, v) * v i) ∧
      (∀ u ∈ U₁, ∀ i, P i (u, 0) = fderiv ℝ (fun w => f (u, w)) 0 (Pi.single i 1)) := by
  let U : Set ((Fin d → ℝ) × (Fin d → ℝ)) := U₁ ×ˢ ball 0 r
  have hU : IsOpen U := hU₁.prod isOpen_ball
  let Φ : ((Fin d → ℝ) × (Fin d → ℝ)) × ℝ → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun p => (p.1.1, p.2 • p.1.2)
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    (contDiff_fst.comp contDiff_fst).prod (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  let W : Set (((Fin d → ℝ) × (Fin d → ℝ)) × ℝ) := Φ ⁻¹' U
  have hW : IsOpen W := hU.preimage hΦ_smooth.continuous
  have hUW : ∀ x ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ W := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ s ⟨hs0, hs1⟩
    refine ⟨hu, ?_⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hs0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs1) hv
  let P : Fin d → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun i p =>
    ∫ s in (0 : ℝ)..1, fderiv ℝ f (p.1, s • p.2) (0, Pi.single i 1)
  have hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) U := by
    intro i
    let F : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ → ℝ := fun p s =>
      fderiv ℝ f (p.1, s • p.2) (0, Pi.single i 1)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hF : ContDiffOn ℝ ∞ (Function.uncurry F) W :=
      (hfd.comp hΦ_smooth.contDiffOn (fun _ hp => hp)).clm_apply contDiffOn_const
    exact smoothIntegralOn hU hW hUW F hF
  refine ⟨P, hP_smooth, ?_, ?_⟩
  · intro u hu v hv
    let γ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun s => (u, s • v)
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ s) (0, v)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hmem : γ s ∈ U := hUW (u, v) ⟨hu, hv⟩ s hs
      have hda : DifferentiableAt ℝ f (γ s) :=
        (hf.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
      have hγ : HasDerivAt γ (0, v) s := by
        simpa using (hasDerivAt_const s u).prod ((hasDerivAt_id s).smul_const v)
      exact hda.hasFDerivAt.comp_hasDerivAt s hγ
    have hint : IntervalIntegrable (fun s => fderiv ℝ f (γ s) (0, v)) volume 0 1 := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
      have hcont : ContinuousOn (fun s => fderiv ℝ f (γ s) (0, v)) (Icc (0 : ℝ) 1) :=
        ((hfd.continuousOn.comp
          (continuousOn_const.prod (continuousOn_id.smul continuousOn_const))
          fun s hs => hUW (u, v) ⟨hu, hv⟩ s hs).clm_apply continuousOn_const)
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hγ0 : γ 0 = (u, 0) := by simp [γ]
    have hγ1 : γ 1 = (u, v) := by simp [γ]
    rw [hγ1, hγ0] at hftc
    rw [← hftc]
    have hdecomp : ∀ s : ℝ, fderiv ℝ f (u, s • v) (0, v) =
        ∑ i : Fin d, fderiv ℝ f (u, s • v) (0, Pi.single i 1) * v i := by
      intro s
      have hv_eq : ((0 : Fin d → ℝ), v) =
          ∑ i : Fin d, v i • ((0 : Fin d → ℝ), (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext j
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul, smul_eq_mul, mul_comm]
    simp_rw [γ, hdecomp]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [P, intervalIntegral.integral_mul_const]
    · intro i _
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
      have hcont : ContinuousOn (fun s => fderiv ℝ f (u, s • v) (0, Pi.single i 1) * v i)
          (Icc (0 : ℝ) 1) :=
        ((hfd.continuousOn.comp
          (continuousOn_const.prod (continuousOn_id.smul continuousOn_const))
          fun s hs => hUW (u, v) ⟨hu, hv⟩ s hs).clm_apply continuousOn_const).mul continuousOn_const
      exact hcont.intervalIntegrable_of_Icc zero_le_one
  · intro u hu i
    simp only [P, smul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    have hmem : (u, (0 : Fin d → ℝ)) ∈ U := ⟨hu, mem_ball_self hr⟩
    have hda : DifferentiableAt ℝ f (u, (0 : Fin d → ℝ)) :=
      (hf.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun w : Fin d → ℝ => (u, w))
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ)) (0 : Fin d → ℝ) :=
      (hasFDerivAt_const u (0 : Fin d → ℝ)).prod (hasFDerivAt_id (0 : Fin d → ℝ))
    have hc := hda.hasFDerivAt.comp (0 : Fin d → ℝ) hinr
    change (fderiv ℝ f (u, 0)) (0, Pi.single i 1) = (fderiv ℝ (f ∘ Prod.mk u) 0) (Pi.single i 1)
    rw [hc.fderiv]
    rfl

/-- Second-order smooth Hadamard factorization on `U₁ ×ˢ Metric.ball 0 r`. -/
theorem hadamard_second {d : ℕ} {U₁ : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) {r : ℝ} (hr : 0 < r)
    {f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U₁ ×ˢ ball 0 r)) :
    ∃ Q : Fin d → Fin d → (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (Q i j) (U₁ ×ˢ ball 0 r)) ∧
      ∀ u ∈ U₁, ∀ v ∈ ball 0 r,
        f (u, v) - f (u, 0) - ∑ i, fderiv ℝ (fun w => f (u, w)) 0 (Pi.single i 1) * v i =
          ∑ i, ∑ j, Q i j (u, v) * v j * v i := by
  obtain ⟨P, hPs, hPeq, hP0⟩ := hadamard_first hU₁ hr hf
  choose Q hQs hQeq _ using fun i => hadamard_first hU₁ hr (hPs i)
  refine ⟨Q, hQs, fun u hu v hv => ?_⟩
  rw [hPeq u hu v hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hP0 u hu i, ← sub_mul, hQeq i u hu v hv, Finset.sum_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
