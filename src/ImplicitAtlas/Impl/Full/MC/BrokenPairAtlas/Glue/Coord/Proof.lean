import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof

/-!
# Local coordinates at a critical point (Weber, Theorem 3.9, Step 1)

At a nondegenerate critical point of index `k` there are coordinates on a ball in
`ℝᵏ × ℝᵐ` in which the descending gradient flow solves `z' = (A₁z₁, A₂z₂) + g z`, with `A₁`
expanding, `A₂` contracting, `g` of class `C¹` with vanishing one jet at `0`, and `g` globally
Lipschitz with an arbitrarily small constant.

Instead of straightening the invariant manifolds as in Weber, the splitting is obtained from a
`g`-orthonormal eigenframe of the linearized gradient and the higher order terms are cut off.
-/

noncomputable section
open scoped Manifold ContDiff Topology NNReal
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Coord

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.StableManifold

attribute [local instance 2000] GradientFlowExistence.t2_normed

/-- Cutting off a smooth map with vanishing one jet at `0`: near `0` the map is unchanged and
globally the result has an arbitrarily small Lipschitz constant. -/
theorem exists_small {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (R : P → Q) (hR : ContDiff ℝ ∞ R) (h0 : R 0 = 0) (h1 : fderiv ℝ R 0 = 0)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (g : P → Q) (δ : ℝ), 0 < δ ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      LipschitzWith ε g ∧ ∀ u ∈ Metric.ball (0 : P) δ, g u = R u := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let b : ContDiffBump (0 : P) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ 1 (b : P → ℝ) := b.contDiff
  obtain ⟨C, hC⟩ := (hbs.continuous_fderiv le_rfl).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have h13 : (0 : ℝ) < 1 + 3 * C := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (1 + 3 * C) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hε' h13
  have hηC : η * (1 + 3 * C) = ε := by rw [hη]; exact div_mul_cancel₀ _ h13.ne'
  have hRd : Differentiable ℝ R := hR.differentiable hd1
  have hsmall : ∀ᶠ x in 𝓝 (0 : P), ‖fderiv ℝ R x‖ < η := by
    have hc : ContinuousAt (fun x => ‖fderiv ℝ R x‖) 0 :=
      (hR.continuous_fderiv hd1).norm.continuousAt
    refine hc.eventually_lt_const ?_
    show ‖fderiv ℝ R 0‖ < η
    rw [h1, norm_zero]
    exact hη0
  obtain ⟨r, hr, hrR⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have hgrow : ∀ x ∈ Metric.ball (0 : P) r, ‖R x‖ ≤ η * ‖x‖ := by
    intro x hx
    have h := (convex_ball (0 : P) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := R)
      (C := η) (fun y _ => hRd y) (fun y hy => (hrR y hy).le) (Metric.mem_ball_self hr) hx
    rwa [h0, sub_zero, sub_zero] at h
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨g, hg⟩ : ∃ g : P → Q, g = fun u => b (δ⁻¹ • u) • R u := ⟨_, rfl⟩
  have hgs : ContDiff ℝ 1 g := by
    rw [hg]
    exact (hbs.comp (contDiff_id.const_smul δ⁻¹)).smul (hR.of_le hd1)
  have hgR : ∀ u ∈ Metric.ball (0 : P) δ, g u = R u := by
    intro u hu
    have hu' : ‖u‖ < δ := mem_ball_zero_iff.mp hu
    have h2 : b (δ⁻¹ • u) = 1 := by
      refine b.one_of_mem_closedBall ?_
      show δ⁻¹ • u ∈ Metric.closedBall (0 : P) 1
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
        inv_mul_le_iff₀ hδ0, mul_one]
      exact hu'.le
    rw [hg]
    show b (δ⁻¹ • u) • R u = R u
    rw [h2, one_smul]
  have hg0 : g =ᶠ[𝓝 0] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : P) hδ0] with u hu using hgR u hu
  have hbound : ∀ u, ‖fderiv ℝ g u‖ ≤ ε := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : P) r
    · have hu' : ‖u‖ < r := mem_ball_zero_iff.mp hu
      have hsm : HasFDerivAt (fun y : P => δ⁻¹ • y) (δ⁻¹ • ContinuousLinearMap.id ℝ P) u :=
        (hasFDerivAt_id u).const_smul δ⁻¹
      have hb1 : HasFDerivAt (b : P → ℝ) (fderiv ℝ (b : P → ℝ) (δ⁻¹ • u)) (δ⁻¹ • u) :=
        ((hbs.differentiable le_rfl) _).hasFDerivAt
      have hb2 := hb1.comp u hsm
      have hd := hb2.smul (hRd u).hasFDerivAt
      have e : fderiv ℝ g u = b (δ⁻¹ • u) • fderiv ℝ R u +
          ((fderiv ℝ (b : P → ℝ) (δ⁻¹ • u)).comp
            (δ⁻¹ • ContinuousLinearMap.id ℝ P)).smulRight (R u) := by
        rw [hg]
        exact hd.fderiv
      rw [e]
      have n1 : ‖b (δ⁻¹ • u) • fderiv ℝ R u‖ ≤ η := by
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg b.nonneg]
        calc b (δ⁻¹ • u) * ‖fderiv ℝ R u‖ ≤ 1 * η :=
              mul_le_mul b.le_one (hrR u hu).le (norm_nonneg _) zero_le_one
          _ = η := one_mul _
      have n2 : ‖(fderiv ℝ (b : P → ℝ) (δ⁻¹ • u)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ P)‖ ≤ C * δ⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [norm_inv, Real.norm_of_nonneg hδ0.le]
        calc δ⁻¹ * ‖ContinuousLinearMap.id ℝ P‖ ≤ δ⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                (inv_nonneg.mpr hδ0.le)
          _ = δ⁻¹ := mul_one _
      have n3 : ‖R u‖ ≤ η * (3 * δ) := by
        refine (hgrow u hu).trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
        rw [hδ]
        linarith
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have n4 := mul_le_mul n2 n3 (norm_nonneg _) (mul_nonneg hC0 (inv_nonneg.mpr hδ0.le))
      have n5 : C * δ⁻¹ * (η * (3 * δ)) = 3 * C * η := by
        have : δ ≠ 0 := hδ0.ne'
        field_simp
        ring
      rw [n5] at n4
      calc _ ≤ η + 3 * C * η := add_le_add n1 n4
        _ = η * (1 + 3 * C) := by ring
        _ = ε := hηC
    · have hu' : r ≤ ‖u‖ := by
        rw [mem_ball_zero_iff, not_lt] at hu
        exact hu
      have hz : g =ᶠ[𝓝 u] fun _ => (0 : Q) := by
        have hopen : IsOpen {v : P | 2 * δ < ‖v‖} := isOpen_lt continuous_const continuous_norm
        have hmem : u ∈ {v : P | 2 * δ < ‖v‖} := by
          show 2 * δ < ‖u‖
          rw [hδ]
          linarith
        filter_upwards [hopen.mem_nhds hmem] with v hv
        have hbz : b (δ⁻¹ • v) = 0 := by
          refine b.zero_of_le_dist ?_
          show (2 : ℝ) ≤ dist (δ⁻¹ • v) 0
          rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
            le_inv_mul_iff₀ hδ0, mul_comm]
          exact (show 2 * δ < ‖v‖ from hv).le
        rw [hg]
        show b (δ⁻¹ • v) • R v = 0
        rw [hbz, zero_smul]
      rw [hz.fderiv_eq]
      have : fderiv ℝ (fun _ : P => (0 : Q)) u = 0 := (hasFDerivAt_const (0 : Q) u).fderiv
      rw [this, norm_zero]
      exact ε.coe_nonneg
  refine ⟨g, δ, hδ0, hgs, ?_, ?_, ?_, hgR⟩
  · rw [hgR 0 (Metric.mem_ball_self hδ0), h0]
  · rw [hg0.fderiv_eq, h1]
  · refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hgs.differentiable le_rfl) fun u => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hbound u

/-- Coordinates at a nondegenerate critical point: the descending gradient flow takes the form
`z' = (A₁z₁, A₂z₂) + g z` (Weber, proof of Theorem 3.9, Step 1). -/
theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorse E f → ∀ r ∈ criticalLocus E f,
      ∃ k m : ℕ, morseIndex E f r = k ∧ k + m = Module.finrank ℝ E ∧
      ∃ (A1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (A2 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ),
        0 < μ ∧ (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) ∧
        (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) ∧
        ∀ ε : ℝ≥0, 0 < ε →
        ∃ (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →
              EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (δ : ℝ)
          (φ : PartialHomeomorph (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) X),
          0 < δ ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ LipschitzWith ε g ∧
          φ.source = Metric.ball 0 δ ∧ φ 0 = r ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
            φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
            φ.symm φ.target ∧
          (∀ (z : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (T : ℝ),
            (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z
              ((A1 (z t).1, A2 (z t).2) + g (z t)) (Icc 0 T) t ∧ z t ∈ Metric.ball 0 δ) →
            ∀ t ∈ Icc (0 : ℝ) T, φ (z t) = F.act (-t) (φ (z 0))) ∧
          ∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) x ∈ φ.target) →
            ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ.symm (F.act (-s) x))
              ((A1 (φ.symm (F.act (-t) x)).1, A2 (φ.symm (F.act (-t) x)).2)
                + g (φ.symm (F.act (-t) x))) (Icc 0 T) t := by
  intro E _ _ X _ _ M J f F hMorse p hp
  obtain ⟨hf, hinjAll⟩ := hMorse
  have hinj := hinjAll p hp
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have hgp : MC.gradient J f p = 0 := (mem_criticalLocus_iff M J f hf p).mp hp
  -- the metric and the linearized gradient at `p`
  obtain ⟨g0, hg0⟩ : ∃ g0 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g0 v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x, V = MC.gradient J f := ⟨_, rfl⟩
  have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hVdef]
    exact contMDiff_gradient M J f hf
  obtain ⟨AE, hAdef⟩ : ∃ AE : E →L[ℝ] E, AE = fderiv ℝ (chartField V p) y0 := ⟨_, rfl⟩
  have hgA : ∀ v w, g0 (AE v) w = hessian E f p v w := by
    intro v w
    rw [hg0, hAdef, hVdef, hy0def]
    exact metric_fderiv_gradient M J f hf p hp v w
  have hHsym : ∀ v w, hessian E f p v w = hessian E f p w v := by
    intro v w
    have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
      ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have h1 : ∀ᶠ y in 𝓝 y0, HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
      filter_upwards [hopen.mem_nhds hy0] with y hy
      exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
    have h2 := second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w
    rw [hy0def] at h2
    exact h2
  have hgsym : ∀ v w, g0 v w = g0 w v := fun v w => by
    rw [hg0, hg0]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g0 v v := fun v hv => by
    rw [hg0]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, hgL⟩ := exists_eigenframe g0 hgsym hgpos AE.toLinearMap
    (fun v w => by
      change g0 (AE v) w = g0 v (AE w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g0 z w) h
      exact hinj h1)
  have hH : ∀ z z' : Ph k m, hessian E f p (L z) (L z') =
      -(∑ i, a i * z.1 i * z'.1 i) + ∑ j, b j * z.2 j * z'.2 j := by
    intro z z'
    rw [← hgA]
    change g0 (AE.toLinearMap (L z)) (L z') = _
    rw [hAL, hgL, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hHd : ∀ z : Ph k m, hessian E f p (L z) (L z) =
      -(∑ i, a i * z.1 i ^ 2) + ∑ j, b j * z.2 j ^ 2 := by
    intro z
    rw [hH]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hkg : IsGreatest (negativeDimensions E f p) k :=
    isGreatest_negative (fun v w => hessian E f p v w) k m a b ha hb L hHd
  have hkm : k + m = Module.finrank ℝ E := by
    rw [← L.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  refine ⟨k, m, hkg.csSup_eq, hkm, ?_⟩
  -- the linear part of the descending field
  obtain ⟨A1, hA1⟩ : ∃ A1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ v i, A1 v i = a i * v i :=
    ⟨((EuclideanSpace.equiv (Fin k) ℝ).symm :
          (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp
        ((ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i).comp
          (EuclideanSpace.equiv (Fin k) ℝ : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))),
      fun _ _ => rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ v j, A2 v j = -(b j) * v j :=
    ⟨((EuclideanSpace.equiv (Fin m) ℝ).symm :
          (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
        ((ContinuousLinearMap.pi fun j => (-(b j)) • ContinuousLinearMap.proj j).comp
          (EuclideanSpace.equiv (Fin m) ℝ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))),
      fun _ _ => rfl⟩
  have hsa : 0 ≤ ∑ i, (a i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  have hsb : 0 ≤ ∑ j, (b j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hb j)).le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + ∑ i, (a i)⁻¹ + ∑ j, (b j)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  have hμa : ∀ i, s⁻¹ ≤ a i := by
    intro i
    have h1 : (a i)⁻¹ ≤ s := by
      have h2 := Finset.single_le_sum (f := fun i => (a i)⁻¹)
        (fun j _ => (inv_pos.mpr (ha j)).le) (Finset.mem_univ i)
      rw [hs]
      linarith
    have h3 := inv_anti₀ (inv_pos.mpr (ha i)) h1
    rwa [inv_inv] at h3
  have hμb : ∀ j, s⁻¹ ≤ b j := by
    intro j
    have h1 : (b j)⁻¹ ≤ s := by
      have h2 := Finset.single_le_sum (f := fun j => (b j)⁻¹)
        (fun j _ => (inv_pos.mpr (hb j)).le) (Finset.mem_univ j)
      rw [hs]
      linarith
    have h3 := inv_anti₀ (inv_pos.mpr (hb j)) h1
    rwa [inv_inv] at h3
  have hE1 : ∀ v, s⁻¹ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v := by
    intro v
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hA1]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [mul_le_mul_of_nonneg_right (hμa i) (mul_self_nonneg (v i))]
  have hE2 : ∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(s⁻¹ * ‖w‖ ^ 2) := by
    intro w
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hA2]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [mul_le_mul_of_nonneg_right (hμb j) (mul_self_nonneg (w j))]
  refine ⟨A1, A2, s⁻¹, inv_pos.mpr hs0, hE1, hE2, fun ε hε => ?_⟩
  -- the chart adapted to the splitting
  obtain ⟨vc, rc, hvc, hrc, hball, hvcV⟩ := exists_cutoff V hVs p
  rw [← hy0def] at hball hvcV
  obtain ⟨Lc, hLc⟩ : ∃ Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] E,
      ∀ u, Lc u = L (fun i => u.1 i, fun j => u.2 j) :=
    ⟨((EuclideanSpace.equiv (Fin k) ℝ).prod (EuclideanSpace.equiv (Fin m) ℝ)).trans
      L.toContinuousLinearEquiv, fun _ => rfl⟩
  have haff : ContDiff ℝ ∞ fun u => y0 + Lc u := contDiff_const.add Lc.contDiff
  obtain ⟨R, hRdef⟩ : ∃ R : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m),
      R = fun u => -(Lc.symm (vc (y0 + Lc u))) - (A1.prodMap A2) u := ⟨_, rfl⟩
  have hRs : ContDiff ℝ ∞ R := by
    rw [hRdef]
    exact ((Lc.symm.contDiff.comp (hvc.comp haff)).neg).sub (A1.prodMap A2).contDiff
  have hfield0 : chartField V p y0 = 0 := by
    rw [chartField_eq]
    have h1 : V ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0, hVdef]
      exact hgp
    rw [h1]
    exact map_zero _
  have hR0 : R 0 = 0 := by
    rw [hRdef]
    show -(Lc.symm (vc (y0 + Lc 0))) - (A1.prodMap A2) 0 = 0
    rw [map_zero Lc, add_zero, hvcV y0 (Metric.mem_ball_self hrc), hfield0, map_zero Lc.symm,
      map_zero (A1.prodMap A2), neg_zero, sub_zero]
  have hDR : fderiv ℝ R 0 = 0 := by
    have hvA : fderiv ℝ vc y0 = AE := by
      rw [hAdef]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [Metric.ball_mem_nhds y0 hrc] with y hy using hvcV y hy
    have h1 : HasFDerivAt (fun u => y0 + Lc u)
        (Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E) 0 :=
      (Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E).hasFDerivAt.const_add y0
    have h2 : HasFDerivAt vc AE ((fun u => y0 + Lc u) 0) := by
      have e : (fun u => y0 + Lc u) 0 = y0 := by simp
      rw [e, ← hvA]
      exact ((hvc.differentiable hd1) y0).hasFDerivAt
    have h3 : HasFDerivAt R (-((Lc.symm : E →L[ℝ]
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))).comp
        (AE.comp (Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E))) -
        A1.prodMap A2) 0 := by
      rw [hRdef]
      exact (((Lc.symm : E →L[ℝ]
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp 0
          (h2.comp 0 h1)).neg).sub (A1.prodMap A2).hasFDerivAt
    rw [h3.fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    show -(Lc.symm (AE (Lc u))) - (A1 u.1, A2 u.2) = 0
    have h4 : AE (Lc u) = Lc (-(A1 u.1), -(A2 u.2)) := by
      rw [hLc, hLc]
      refine (hAL _).trans (congrArg L (Prod.ext (funext fun i => ?_) (funext fun j => ?_)))
      · show -(a i) * u.1 i = -(A1 u.1 i)
        rw [hA1, neg_mul]
      · show b j * u.2 j = -(A2 u.2 j)
        rw [hA2, neg_mul, neg_neg]
    rw [h4, Lc.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · show -(-(A1 u.1)) - A1 u.1 = 0
      rw [neg_neg, sub_self]
    · show -(-(A2 u.2)) - A2 u.2 = 0
      rw [neg_neg, sub_self]
  obtain ⟨g, δ1, hδ1, hgs, hgz, hgd, hglip, hgR⟩ := exists_small R hRs hR0 hDR ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δ1 (rc /
      (‖(Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E)‖ + 1)) :=
    ⟨_, rfl⟩
  have hN : (0 : ℝ) <
      ‖(Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E)‖ + 1 := by
    positivity
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hδ1 (div_pos hrc hN)
  have hsub : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
      y0 + Lc u ∈ Metric.ball y0 rc := by
    intro u hu
    have hu' : ‖u‖ < δ := mem_ball_zero_iff.mp hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h1 : ‖Lc u‖ ≤ ‖(Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E)‖ *
        ‖u‖ := (Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E).le_opNorm u
    have h2 : (‖(Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E)‖ + 1) * δ
        ≤ rc := by
      rw [mul_comm, ← le_div_iff₀ hN, hδ]
      exact min_le_right _ _
    refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu'.le (norm_nonneg _)) ?_
    exact mul_lt_mul_of_pos_right (lt_add_one _) hδ0
  have hsrc : (extChartAt 𝓘(ℝ, E) p).source = (chartAt E p).source := extChartAt_source _ _
  have hκc : ContinuousOn (fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0))
      (chartAt E p).source := by
    rw [← hsrc]
    exact Lc.symm.continuous.comp_continuousOn
      ((continuousOn_extChartAt p).sub continuousOn_const)
  have hright : ∀ x ∈ (chartAt E p).source,
      (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc (Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0))) = x := by
    intro x hx
    rw [Lc.apply_symm_apply, add_sub_cancel]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (by rw [hsrc]; exact hx)
  have hleft : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
      Lc.symm (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) - y0) = u := by
    intro u hu
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hball (hsub u hu)), add_sub_cancel_left,
      Lc.symm_apply_apply]
  have hmaps : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
      (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) ∈ (chartAt E p).source := by
    intro u hu
    rw [← hsrc]
    exact (extChartAt 𝓘(ℝ, E) p).map_target (hball (hsub u hu))
  obtain ⟨φ, hφs, hφt, hφf, hφi⟩ : ∃ φ : PartialHomeomorph
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) X,
      φ.source = Metric.ball 0 δ ∧
      φ.target = (chartAt E p).source ∩
        (fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0)) ⁻¹' Metric.ball 0 δ ∧
      (∀ u, φ u = (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) ∧
      ∀ x, φ.symm x = Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0) := by
    refine ⟨
      { toFun := fun u => (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)
        invFun := fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0)
        source := Metric.ball 0 δ
        target := (chartAt E p).source ∩
          (fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0)) ⁻¹' Metric.ball 0 δ
        map_source' := fun u hu => ⟨hmaps u hu, by
          show Lc.symm (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) - y0) ∈
            Metric.ball 0 δ
          rw [hleft u hu]
          exact hu⟩
        map_target' := fun x hx => hx.2
        left_inv' := hleft
        right_inv' := fun x hx => hright x hx.1
        open_source := Metric.isOpen_ball
        open_target := hκc.isOpen_inter_preimage (chartAt E p).open_source Metric.isOpen_ball
        continuousOn_toFun := (continuousOn_extChartAt_symm p).comp haff.continuous.continuousOn
          (fun u hu => hball (hsub u hu))
        continuousOn_invFun := hκc.mono inter_subset_left },
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hφ0 : φ 0 = p := by rw [hφf, map_zero Lc, add_zero, hq0]
  have hφsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
      φ φ.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
        (fun u => (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) (Metric.ball 0 δ) :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).comp haff.contMDiff.contMDiffOn
        fun u hu => hball (hsub u hu)
    rw [hφs]
    exact h1.congr fun u _ => hφf u
  have hφism : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
      φ.symm φ.target := by
    have h1 : ContDiff ℝ ∞ fun y : E => Lc.symm (y - y0) :=
      Lc.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
        (fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0)) φ.target := by
      refine h1.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (n := ∞) (x := p)).mono ?_)
      rw [hφt]
      exact inter_subset_left
    exact h2.congr fun x _ => hφi x
  -- the descending field in the adapted coordinates
  obtain ⟨Vg, hVg⟩ : ∃ Vg : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m),
      Vg = fun u => (A1 u.1, A2 u.2) + g u := ⟨_, rfl⟩
  have hfield : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
      Vg w = -(Lc.symm (chartField V p (y0 + Lc w))) := by
    intro w hw
    have hw1 : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ1 :=
      Metric.ball_subset_ball (hδ ▸ min_le_left _ _) hw
    rw [hVg]
    show (A1 w.1, A2 w.2) + g w = _
    have e : R w = -(Lc.symm (chartField V p (y0 + Lc w))) - (A1.prodMap A2) w := by
      rw [hRdef]
      show -(Lc.symm (vc (y0 + Lc w))) - (A1.prodMap A2) w = _
      rw [hvcV _ (hsub w hw)]
    rw [hgR w hw1, e]
    show (A1.prodMap A2) w + (-(Lc.symm (chartField V p (y0 + Lc w))) - (A1.prodMap A2) w) = _
    rw [add_sub_cancel]
  have hVglip : LipschitzWith (‖A1.prodMap A2‖₊ + ε) Vg := by
    rw [hVg]
    exact (A1.prodMap A2).lipschitz.add hglip
  have hFV : ∀ (x : X) (s : ℝ), HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.act s x))) := by
    intro x s
    rw [hVdef]
    exact (gradientLine_iff M J f _).mp (F.solves x) s
  have hderiv : ∀ (x : X) (τ : ℝ), F.act (-τ) x ∈ φ.target →
      HasDerivAt (fun s => φ.symm (F.act (-s) x)) (Vg (φ.symm (F.act (-τ) x))) τ := by
    intro x τ hτ
    obtain ⟨q, hqdef⟩ : ∃ q, q = F.act (-τ) x := ⟨_, rfl⟩
    have hwmem : φ.symm q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
        δ := by
      rw [← hφs, hqdef]
      exact φ.map_target hτ
    have hq : q ∈ (chartAt E p).source := by
      rw [hφt] at hτ
      rw [hqdef]
      exact hτ.1
    have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) τ
        (-(ContinuousLinearMap.id ℝ ℝ)) := (hasFDerivAt_id τ).neg.hasMFDerivAt
    have h1 := HasMFDerivAt.comp (g := fun t => F.act t x) (f := fun s : ℝ => -s) τ
      (hFV x (-τ)) hneg
    have he : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act (-τ) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act (-τ) x)) := by
      rw [← hqdef]
      exact (mdifferentiableAt_extChartAt hq).hasMFDerivAt
    have h2 := HasMFDerivAt.comp (g := extChartAt 𝓘(ℝ, E) p)
      (f := (fun t => F.act t x) ∘ fun s : ℝ => -s) τ he h1
    have h3 := (hasMFDerivAt_iff_hasFDerivAt.1 h2).hasDerivAt
    have hval : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act (-τ) x))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.act (-τ) x)))
          ((-(ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ))) =
        -(chartField V p (extChartAt 𝓘(ℝ, E) p q)) := by
      rw [← hqdef]
      have e1 : ((1 : ℝ →L[ℝ] ℝ).smulRight (V q)) ((-(ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ)) =
          -(V q) := by
        show (-(1 : ℝ)) • V q = -(V q)
        rw [neg_one_smul]
      rw [e1, mfderiv_chart p q hq]
      refine (map_neg (tangentCoordChange 𝓘(ℝ, E) q p q) (V q)).trans (congrArg Neg.neg ?_)
      have e2 : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p q) = q :=
        (extChartAt 𝓘(ℝ, E) p).left_inv (by rw [hsrc]; exact hq)
      rw [chartField_eq]
      have key : ∀ z, z = q → tangentCoordChange 𝓘(ℝ, E) q p q (V q) =
          tangentCoordChange 𝓘(ℝ, E) z p z (V z) := by
        rintro z rfl
        rfl
      exact key _ e2
    have h4 : HasDerivAt (fun s => extChartAt 𝓘(ℝ, E) p (F.act (-s) x))
        (-(chartField V p (extChartAt 𝓘(ℝ, E) p q))) τ := by
      rw [← hval]
      exact h3
    have h5 := (Lc.symm : E →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))).hasFDerivAt.comp_hasDerivAt τ
      (h4.sub_const y0)
    have h6 : (fun s => φ.symm (F.act (-s) x)) =
        fun s => Lc.symm (extChartAt 𝓘(ℝ, E) p (F.act (-s) x) - y0) :=
      funext fun s => hφi _
    have h7 : Vg (φ.symm (F.act (-τ) x)) =
        Lc.symm (-(chartField V p (extChartAt 𝓘(ℝ, E) p q))) := by
      rw [← hqdef, hfield _ hwmem, map_neg Lc.symm, hφi, Lc.apply_symm_apply,
        add_sub_cancel]
    rw [h6, h7]
    exact h5
  have hsc : ∀ x : X, Continuous fun s : ℝ => F.act (-s) x := by
    intro x
    exact F.smooth.continuous.comp (continuous_neg.prod_mk continuous_const)
  refine ⟨g, δ, φ, hδ0, hgs, hgz, hgd, hglip, hφs, hφ0, hφsm, hφism, ?_, ?_⟩
  · intro z T hz
    obtain ⟨x, hx⟩ : ∃ x, x = φ (z 0) := ⟨_, rfl⟩
    rw [← hx]
    have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).1.continuousWithinAt
    have hzsrc : ∀ t ∈ Icc (0 : ℝ) T, z t ∈ φ.source := fun t ht => by
      rw [hφs]
      exact (hz t ht).2
    have hφz : ContinuousOn (fun t => φ (z t)) (Icc 0 T) := φ.continuousOn.comp hzc hzsrc
    have hmain : Icc (0 : ℝ) T ⊆ {t | φ (z t) = F.act (-t) x} := by
      rcases lt_or_le T 0 with hT | hT
      · rw [Icc_eq_empty (not_le.mpr hT)]
        exact empty_subset _
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
      · have h := (hφz.prod (hsc x).continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_diagonal
        rw [inter_comm]
        exact h
      · show φ (z 0) = F.act (-0) x
        rw [neg_zero, F.initial, hx]
      · rintro t ⟨ht, ht0, htT⟩
        have htI : t ∈ Icc (0 : ℝ) T := ⟨ht0, htT.le⟩
        have hmem : F.act (-t) x ∈ φ.target := by
          rw [← (show φ (z t) = F.act (-t) x from ht)]
          exact φ.map_source (hzsrc t htI)
        obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff.mp
          ((hsc x).continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hmem))
        obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (t + η / 2) T := ⟨_, rfl⟩
        have htc : t < c := by rw [hc]; exact lt_min (by linarith) htT
        have hcT : c ≤ T := hc ▸ min_le_right _ _
        have htar : ∀ τ ∈ Icc t c, F.act (-τ) x ∈ φ.target := by
          intro τ hτ
          refine hηt ?_
          have h1 : τ ≤ t + η / 2 := hτ.2.trans (hc ▸ min_le_left _ _)
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
          linarith
        have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ u => Vg u)
          (s := fun _ => univ) (K := ‖A1.prodMap A2‖₊ + ε)
          (f := z) (g := fun s => φ.symm (F.act (-s) x)) (a := t) (b := c)
          (fun _ _ => hVglip.lipschitzOnWith)
          (hzc.mono (Icc_subset_Icc ht0 hcT))
          (fun τ hτ => by
            have hτ0 : 0 ≤ τ := ht0.trans hτ.1
            have hτT : τ < T := hτ.2.trans_le hcT
            have h1 := (hz τ ⟨hτ0, hτT.le⟩).1.mono_of_mem_nhdsWithin
              (Icc_mem_nhdsGE_of_mem ⟨hτ0, hτT⟩)
            rw [hVg]
            exact h1)
          (fun _ _ => trivial)
          (fun τ hτ => (hderiv x τ (htar τ hτ)).continuousAt.continuousWithinAt)
          (fun τ hτ => (hderiv x τ (htar τ (Ico_subset_Icc_self hτ))).hasDerivWithinAt)
          (fun _ _ => trivial)
          (by
            show z t = φ.symm (F.act (-t) x)
            rw [← (show φ (z t) = F.act (-t) x from ht)]
            exact (φ.left_inv (hzsrc t htI)).symm)
        have hIoc : Ioc t c ⊆ {t | φ (z t) = F.act (-t) x} := by
          intro τ hτ
          have hτI : τ ∈ Icc t c := Ioc_subset_Icc_self hτ
          show φ (z τ) = F.act (-τ) x
          rw [huniq hτI]
          exact φ.right_inv (htar τ hτI)
        exact mem_of_superset (Ioc_mem_nhdsGT htc) hIoc
    intro t ht
    exact hmain ht
  · intro x T hx t ht
    have h := (hderiv x t (hx t ht)).hasDerivWithinAt (s := Icc 0 T)
    rw [hVg] at h
    exact h

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Coord
