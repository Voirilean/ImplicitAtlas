import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.EL.FloerCompactify

/-! # Smooth map homotopies in a fixed relative class

Given a fixed admissible path `P` and two smooth cylinder maps `U, V` (constant outside a compact
interval in `s`) with the same `floerRelativeClass`, we construct a smooth 1-parameter family
`W : ℝ → FloerCylinderMap T p q` constant outside a uniform compact interval in `s` with
`W 0 = U`, `W 1 = V`, and prove that `τ ↦ (P, W τ)` is continuous in `FloerStage.standard`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
open scoped Manifold ContDiff ENNReal

/-! ### Conversion between `ContDiff` and product-charted `ContMDiff` on `ℝ × PlaneCoord` -/

private theorem contMDiff_prod_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × PlaneCoord → E} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, E) ∞ f := by
  rw [contMDiff_iff]
  refine ⟨hf.continuous, fun _ _ => ?_⟩
  simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    prodChartedSpace_chartAt, chartAt_self_eq] using hf.contDiffOn

private theorem contDiffOn_of_contMDiffOn_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × PlaneCoord → E} {s : Set (ℝ × PlaneCoord)}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, E) ∞ f s) :
    ContDiffOn ℝ ∞ f s := by
  have h2 := (contMDiffOn_iff.1 hf).2 (0, 0) 0
  simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    prodChartedSpace_chartAt, chartAt_self_eq] using h2

/-! ### Smooth retraction with `ContMDiff` embedding -/

section SmoothRetraction

variable {E B M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] (I : ModelWithCorners ℝ E B) [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

theorem exists_smooth_retraction_mdiff (hI : range I = univ) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : EuclideanSpace ℝ (Fin N) → M),
      0 < ε ∧ ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ (∀ x, r (e x) = x) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ r (thickening ε (range e)) := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := toEuclidean
  let h₀ : B ≃ₜ E :=
    { toFun := I
      invFun := I.symm
      left_inv := I.left_inv
      right_inv := fun y => I.right_inv (by rw [hI]; exact mem_univ y)
      continuous_toFun := I.continuous
      continuous_invFun := I.continuous_symm }
  let h : B ≃ₜ EuclideanSpace ℝ (Fin n) := h₀.trans L.toHomeomorph
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
    h.toPartialHomeomorph.singletonChartedSpace (by simp)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) B M
  have hext : ∀ x z : M, extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x z = L (extChartAt I x z) :=
    fun _ _ => rfl
  have hsrc : ∀ x : M, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).source =
      (extChartAt I x).source := by
    intro x
    rw [extChartAt_source, extChartAt_source]
    change ((chartAt B x).trans h.toPartialHomeomorph).source = (chartAt B x).source
    simp [PartialHomeomorph.trans_source]
  have hsymm : ∀ (x : M) w, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).symm w =
      (extChartAt I x).symm (L.symm w) := fun _ _ => rfl
  have htarget : ∀ (x : M) w, w ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).target →
      L.symm w ∈ (extChartAt I x).target := by
    intro x w hw
    have h1 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).map_target hw
    have h2 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).right_inv hw
    rw [hsrc] at h1
    have h3 := (extChartAt I x).map_source h1
    rw [hsymm] at h3 h2
    rw [hext] at h2
    have h4 : extChartAt I x ((extChartAt I x).symm (L.symm w)) = L.symm w := by
      apply L.injective
      rw [h2, L.apply_symm_apply]
    rwa [h4] at h3
  haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    have hbe : b = h.toPartialHomeomorph := hb
    have hbe' : b' = h.toPartialHomeomorph := hb'
    subst hbe hbe'
    have key := ((contDiffGroupoid ∞ I).compatible ha ha').1
    refine (L.contDiff.comp_contDiffOn (key.comp L.symm.contDiff.contDiffOn ?_)).congr
      fun w _ => rfl
    intro w hw
    refine ⟨?_, by rw [hI]; exact mem_univ _⟩
    have hw1 := hw.1
    simp [PartialHomeomorph.trans_source, PartialHomeomorph.trans_target] at hw1 ⊢
    exact hw1
  have hid1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (k.comp L.symm.contDiff.contDiffOn ?_).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨htarget x w hw, hw'⟩
  have hid2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (L.contDiff.comp_contDiffOn (k.mono ?_)).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨hw, ?_⟩
    rw [mem_preimage, hsrc] at hw'
    exact hw'
  obtain ⟨N, e, he, hemb, himm⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨ε, r, hε, hre, hr, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      M n N e he hemb.injective himm
  exact ⟨N, e, ε, r, hε, he.comp hid2, hre, hid1.comp_contMDiffOn hr⟩

end SmoothRetraction

/-! ### 3D mollifier periodic in the angular coordinate -/

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private def pt3 (τ a s : ℝ) : Space3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![τ, a, s]

private def dir3 : Space3 := EuclideanSpace.single 1 1

private def cover3 (p : Space3) : ℝ × (FloerTime × ℝ) := (p 0, ((p 1 : FloerTime), p 2))

private theorem abs_coord3_le (p : Space3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) p
  simpa [EuclideanSpace.inner_single_left] using h

private theorem continuous_coord3 (i : Fin 3) : Continuous fun p : Space3 => p i :=
  (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous

private theorem continuous_cover3 : Continuous cover3 :=
  (continuous_coord3 0).prod_mk
    ((continuous_quotient_mk'.comp (continuous_coord3 1)).prod_mk (continuous_coord3 2))

private theorem dist_cover3_le (p q : Space3) : dist (cover3 p) (cover3 q) ≤ dist p q := by
  have hc : ∀ i, |p i - q i| ≤ dist p q := fun i => by
    rw [dist_eq_norm]
    exact abs_coord3_le (p - q) i
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le (hc 0) (max_le ?_ (hc 2))
  change dist (p 1 : FloerTime) (q 1 : FloerTime) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (quotient_norm_mk_le _ _).trans (hc 1)

private theorem contDiff_pairTo3 :
    ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => pt3 z.1 (z.2 0) (z.2 1)) := by
  let L : ℝ × PlaneCoord →ₗ[ℝ] Space3 :=
    { toFun := fun z => pt3 z.1 (z.2 0) (z.2 1)
      map_add' := fun z₁ z₂ => by
        ext i; fin_cases i <;> simp [pt3]
      map_smul' := fun c z => by
        ext i; fin_cases i <;> simp [pt3] }
  exact L.toContinuousLinearMap.contDiff

private theorem exists_smooth_near3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (F : ℝ × (FloerTime × ℝ) → V) (hF : Continuous F) (S : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ G : ℝ × PlaneCoord → V, ContDiff ℝ ∞ G ∧
      (∀ τ y, G (τ, y + planeDir 0) = G (τ, y)) ∧
      ∀ τ y, τ ∈ Icc (-1 : ℝ) 1 → |y 1| ≤ S → dist (G (τ, y)) (F (τ, cover y)) ≤ δ := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hK : IsCompact (Icc (-2 : ℝ) 2 ×ˢ ((univ : Set FloerTime) ×ˢ Icc (-(S + 1)) (S + 1))) :=
    isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) δ hδ
  have hm : 0 < min η 1 := lt_min hη one_pos
  let φ : ContDiffBump (0 : Space3) := ⟨min η 1 / 4, min η 1 / 2, by linarith, by linarith⟩
  let f : Space3 → V := fun p => F (cover3 p)
  have hf : Continuous f := hF.comp continuous_cover3
  let G0 : Space3 → V := convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hG0 : ContDiff ℝ ∞ G0 :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable
  refine ⟨fun z => G0 (pt3 z.1 (z.2 0) (z.2 1)), hG0.comp contDiff_pairTo3, ?_, ?_⟩
  · intro τ y
    have hpt : pt3 τ ((y + planeDir 0) 0) ((y + planeDir 0) 1) = pt3 τ (y 0) (y 1) + dir3 := by
      ext i; fin_cases i <;> simp [pt3, dir3, planeDir, EuclideanSpace.single_apply]
    dsimp only
    rw [hpt]
    simp only [G0, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : cover3 (pt3 τ (y 0) (y 1) + dir3 - t) = cover3 (pt3 τ (y 0) (y 1) - t) := by
      have e0 : (pt3 τ (y 0) (y 1) + dir3 - t) 0 = (pt3 τ (y 0) (y 1) - t) 0 := by
        simp [dir3]
      have e1 : (pt3 τ (y 0) (y 1) + dir3 - t) 1 = (pt3 τ (y 0) (y 1) - t) 1 + 1 := by
        simp [dir3]; ring
      have e2 : (pt3 τ (y 0) (y 1) + dir3 - t) 2 = (pt3 τ (y 0) (y 1) - t) 2 := by
        simp [dir3]
      unfold cover3
      rw [e0, e1, e2, AddCircle.coe_add_period]
    simp only [f, e]
  · intro τ y hτ hy
    let p : Space3 := pt3 τ (y 0) (y 1)
    have hcov : cover3 p = (τ, cover y) := by
      simp [cover3, cover, p, pt3]
    dsimp only
    rw [← hcov]
    refine ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable fun x hx => ?_
    have hxp : dist x p < min η 1 / 2 := hx
    have hd : dist (cover3 x) (cover3 p) < min η 1 / 2 := (dist_cover3_le x p).trans_lt hxp
    have h0 : |x 0 - p 0| ≤ dist x p := by rw [dist_eq_norm]; exact abs_coord3_le (x - p) 0
    have h2 : |x 2 - p 2| ≤ dist x p := by rw [dist_eq_norm]; exact abs_coord3_le (x - p) 2
    have hp0 : p 0 = τ := rfl
    have hp2 : p 2 = y 1 := rfl
    have hx0 : x 0 ∈ Icc (-2 : ℝ) 2 := by
      have h0' := abs_sub_le_iff.1 h0
      have hm1 := min_le_right η 1
      rw [hp0] at h0'
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hx2 : |x 2| ≤ S + 1 := by
      have h2' := abs_sub_abs_le_abs_sub (x 2) (p 2)
      have hm1 := min_le_right η 1
      rw [hp2] at h2 h2'
      linarith
    have hp0' : p 0 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hp2' : |p 2| ≤ S + 1 := by rw [hp2]; linarith
    refine (h (cover3 x) ⟨hx0, mem_univ _, abs_le.1 hx2⟩
      (cover3 p) ⟨hp0', mem_univ _, abs_le.1 hp2'⟩ ?_).le
    have := min_le_left η 1
    linarith

/-! ### Continuity of spatial partial derivatives of a smooth 1-parameter family -/

private theorem contDiffOn_chartWordDeriv_param {I : Set ℝ} {O : Set PlaneCoord}
    (hI : IsOpen I) (hO : IsOpen O) {f : ℝ × PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f (I ×ˢ O)) :
    ∀ w : List PlaneCoord,
      ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => chartWordDeriv w (fun y => f (p.1, y)) p.2) (I ×ˢ O)
  | [] => hf
  | v :: w => by
    have ih := contDiffOn_chartWordDeriv_param hI hO hf w
    let g : ℝ × PlaneCoord → ℝ := fun p => chartWordDeriv w (fun y => f (p.1, y)) p.2
    have hg : ContDiffOn ℝ ∞ g (I ×ˢ O) := ih
    have hfd : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => fderiv ℝ g p (0, v)) (I ×ˢ O) := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ g) (I ×ˢ O) :=
        hg.fderiv_of_isOpen (hI.prod hO) (m := ∞) le_rfl
      exact h1.clm_apply contDiffOn_const
    refine hfd.congr fun p hp => ?_
    change fderiv ℝ (fun y => g (p.1, y)) p.2 v = fderiv ℝ g p (0, v)
    have hdiff : DifferentiableAt ℝ g p :=
      (hg.contDiffAt ((hI.prod hO).mem_nhds hp)).differentiableAt (by simp)
    have hin : HasFDerivAt (fun y : PlaneCoord => (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ PlaneCoord) p.2 := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prod (hasFDerivAt_id (𝕜 := ℝ) p.2)
      convert h using 1
    have hcomp : HasFDerivAt (fun y : PlaneCoord => g (p.1, y))
        ((fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ PlaneCoord)) p.2 :=
      HasFDerivAt.comp (f := fun y : PlaneCoord => (p.1, y)) (g := g) p.2 hdiff.hasFDerivAt hin
    rw [hcomp.fderiv]
    rfl

private theorem chartWordDeriv_zero_fun :
    ∀ (w : List PlaneCoord) (y : PlaneCoord), chartWordDeriv w (0 : PlaneCoord → ℝ) y = 0
  | [], _ => rfl
  | v :: w, y => by
    change fderiv ℝ (chartWordDeriv w 0) y v = 0
    have h0 : chartWordDeriv w 0 = fun _ => (0 : ℝ) := funext (chartWordDeriv_zero_fun w)
    rw [h0, fderiv_const]
    simp

private theorem sq_add_le_young {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + c) * a ^ 2 + (1 + c⁻¹) * b ^ 2 := by
  have hsq : 0 ≤ c⁻¹ * (c * a - b) ^ 2 := mul_nonneg (inv_pos.mpr hc).le (sq_nonneg _)
  have hexp : c⁻¹ * (c * a - b) ^ 2 = c * a ^ 2 - 2 * a * b + c⁻¹ * b ^ 2 := by
    field_simp [hc.ne']
    ring
  linarith

private theorem integrableOn_mul_of_hasCompactSupport {U : Set PlaneCoord} (hU : IsOpen U)
    {h φ : PlaneCoord → ℝ} (hh : LocallyIntegrableOn h U volume) (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (htsupp : tsupport φ ⊆ U) :
    IntegrableOn (fun x => h x * φ x) U volume := by
  have hK : IntegrableOn h (tsupport φ) volume := hh.integrableOn_compact_subset htsupp hsupp
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ
  have h1 : IntegrableOn (fun x => h x * φ x) (tsupport φ) volume := by
    refine (hK.norm.const_mul M).mono' (hK.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have h2 : IntegrableOn (fun x => h x * φ x) (U \ tsupport φ) volume := by
    refine (integrableOn_zero (s := U \ tsupport φ) (μ := volume)).congr_fun (fun x hx => ?_)
      (hU.measurableSet.diff (isClosed_tsupport φ).measurableSet)
    simp [image_eq_zero_of_nmem_tsupport hx.2]
  have hUeq : U = tsupport φ ∪ (U \ tsupport φ) := (union_diff_cancel htsupp).symm
  rw [hUeq, integrableOn_union]
  exact ⟨h1, h2⟩

private theorem chartWeakDerivWord_add {U : Set PlaneCoord} (hU : IsOpen U)
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} :
    ∀ w : List PlaneCoord,
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y)
  | [], h₁, h₂ => h₁.add h₂
  | v :: w, ⟨j₁, hj₁, hd₁⟩, ⟨j₂, hj₂, hd₂⟩ =>
    ⟨fun y => j₁ y + j₂ y, chartWeakDerivWord_add hU w hj₁ hj₂,
      ⟨hd₁.1.add hd₂.1, hd₁.2.1.add hd₂.2.1, fun φ hφ => by
        have e1 := hd₁.2.2 φ hφ
        have e2 := hd₂.2.2 φ hφ
        have hφsm : ContDiff ℝ ∞ φ := contDiff_infty.2 hφ.1
        have hφc : Continuous φ := hφsm.continuous
        have hfd_cont : Continuous (fun x => fderiv ℝ φ x v) :=
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp (hφsm.continuous_fderiv (by simp))
        have hfd_supp : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
          hφ.2.1.fderiv_apply ℝ v
        have hfd_tsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ U := by
          refine Subset.trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)) hφ.2.2
          by_contra hnx
          have h0 : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hnx
          have : fderiv ℝ φ x v = 0 := by
            rw [h0.fderiv_eq]
            change fderiv ℝ (fun _ => (0 : ℝ)) x v = 0
            simp
          exact hx this
        have hli1 := integrableOn_mul_of_hasCompactSupport hU hd₁.1 hfd_cont hfd_supp hfd_tsupp
        have hli2 := integrableOn_mul_of_hasCompactSupport hU hd₂.1 hfd_cont hfd_supp hfd_tsupp
        have hri1 := integrableOn_mul_of_hasCompactSupport hU hd₁.2.1 hφc hφ.2.1 hφ.2.2
        have hri2 := integrableOn_mul_of_hasCompactSupport hU hd₂.2.1 hφc hφ.2.1 hφ.2.2
        have hl : ∫ x in U, (j₁ x + j₂ x) * fderiv ℝ φ x v =
            (∫ x in U, j₁ x * fderiv ℝ φ x v) + ∫ x in U, j₂ x * fderiv ℝ φ x v := by
          simp_rw [add_mul]
          exact integral_add hli1 hli2
        have hr : ∫ x in U, (g₁ x + g₂ x) * φ x =
            (∫ x in U, g₁ x * φ x) + ∫ x in U, g₂ x * φ x := by
          simp_rw [add_mul]
          exact integral_add hri1 hri2
        rw [hl, e1, e2, hr]
        ring⟩⟩

private theorem smoothWordWeakOn {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ w : List PlaneCoord,
      ContDiffOn ℝ ∞ (chartWordDeriv w f) U ∧ chartWeakDerivWord U w f (chartWordDeriv w f)
  | [] => ⟨hf, EventuallyEq.rfl⟩
  | v :: w => by
    obtain ⟨hg, hw⟩ := smoothWordWeakOn hU hf w
    have hfd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (chartWordDeriv w f) x v) U :=
      (hg.fderiv_of_isOpen hU (m := ∞) le_rfl).clm_apply contDiffOn_const
    refine ⟨hfd, chartWordDeriv w f, hw,
      hg.continuousOn.locallyIntegrableOn hU.measurableSet,
      hfd.continuousOn.locallyIntegrableOn hU.measurableSet, fun φ hφ => ?_⟩
    obtain ⟨χ, hχ, W, hWo, hKW, h1⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.exists_cutoff
        hφ.2.1 hU hφ.2.2
    let F : PlaneCoord → ℝ := fun y => χ y * chartWordDeriv w f y
    have hχs : ContDiff ℝ ∞ χ := contDiff_infty.2 hχ.1
    have hF : ContDiff ℝ ∞ F := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ U
      · exact hχs.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hy))
      · have h0 : χ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 (fun h => hy (hχ.2.2 h))
        refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const ?_
        filter_upwards [h0] with z hz
        simp [F, hz]
    have hFeq : ∀ y ∈ W, F y = chartWordDeriv w f y := fun y hy => by
      simp [F, h1 hy]
    have hFfd : ∀ y ∈ W, fderiv ℝ F y v = fderiv ℝ (chartWordDeriv w f) y v := fun y hy => by
      have hev : F =ᶠ[𝓝 y] chartWordDeriv w f :=
        Filter.eventuallyEq_of_mem (hWo.mem_nhds hy) hFeq
      rw [hev.fderiv_eq]
    have hweak := (smoothWordWeak hU hF [v]).2
    rcases hweak with ⟨j, hj, hd⟩
    have hj' : j =ᵐ[volume.restrict U] F := hj.symm
    have heq := hd.2.2 φ hφ
    have hL : ∫ x in U, chartWordDeriv w f x * fderiv ℝ φ x v =
        ∫ x in U, j x * fderiv ℝ φ x v := by
      refine setIntegral_congr_ae hU.measurableSet ?_
      filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hj'] with x hx hxU
      rw [hx hxU]
      by_cases hxW : x ∈ tsupport φ
      · rw [hFeq x (hKW hxW)]
      · have h0 : fderiv ℝ φ x v = 0 := by
          have : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hxW
          rw [this.fderiv_eq]
          change fderiv ℝ (fun _ => (0 : ℝ)) x v = 0
          simp
        simp [h0]
    have hR : ∫ x in U, fderiv ℝ (chartWordDeriv w f) x v * φ x =
        ∫ x in U, chartWordDeriv [v] F x * φ x := by
      refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
      by_cases hxW : x ∈ tsupport φ
      · change fderiv ℝ (chartWordDeriv w f) x v * φ x = fderiv ℝ F x v * φ x
        rw [hFfd x (hKW hxW)]
      · simp [image_eq_zero_of_nmem_tsupport hxW]
    rw [hL, heq]
    change -∫ x in U, chartWordDeriv [v] F x * φ x =
      -∫ x in U, fderiv ℝ (chartWordDeriv w f) x v * φ x
    rw [hR]

/-! ### Construction of the smooth homotopy `W` -/

private def clampUnit (τ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 τ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clampUnit_zero : clampUnit 0 = 0 := Subtype.ext (by norm_num [clampUnit])
private theorem clampUnit_one : clampUnit 1 = 1 := Subtype.ext (by norm_num [clampUnit])

private theorem outward_true_periodic {T : FloerTarget} {p q : FloerEnd T}
    (U : FloerCylinderMap T p q) (y : PlaneCoord) :
    U.outward true (y + planeDir 0) = U.outward true y := by
  simp [FloerCylinderMap.outward, planeDir, EuclideanSpace.single_apply, AddCircle.coe_add_period]

private theorem exists_euclidean_homotopy
    {T : FloerTarget} {p q : FloerEnd T}
    (U V : FloerCylinderMap T p q)
    (hUsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true))
    (hVsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (V.outward true))
    (hUconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hVconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      V.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hclass : floerRelativeClass U = floerRelativeClass V)
    {N : ℕ} {e : T.M → EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hε : 0 < ε) (he : ContMDiff T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ∃ (h : ℝ × PlaneCoord → EuclideanSpace ℝ (Fin N)) (S₀ : ℝ),
      1 ≤ S₀ ∧ ContDiff ℝ ∞ h ∧
      (∀ τ y, h (τ, y + planeDir 0) = h (τ, y)) ∧
      (∀ z, h z ∈ thickening ε (range e)) ∧
      (∀ y, h (0, y) = e (U.outward true y)) ∧
      (∀ y, h (1, y) = e (V.outward true y)) ∧
      (∀ τ y, S₀ + 1 ≤ y 1 → h (τ, y) = e (p.loop (y 0 : FloerTime))) ∧
      (∀ τ y, y 1 ≤ -(S₀ + 1) → h (τ, y) = e (q.loop (y 0 : FloerTime))) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  obtain ⟨H⟩ := (floerRelativeClass_eq_iff U V).1 hclass
  let halfMap : Icc (-1 : ℝ) 1 → unitInterval := fun ρ =>
    ⟨((ρ : ℝ) + 1) / 2, by linarith [ρ.2.1], by linarith [ρ.2.2]⟩
  have hhalf_cont : Continuous halfMap :=
    Continuous.subtype_mk ((continuous_subtype_val.add continuous_const).div_const 2) _
  let Fcomp : unitInterval × FloerTime × Icc (-1 : ℝ) 1 → T.M :=
    fun z => H (z.1, halfMap z.2.2) z.2.1
  have hFcomp_cont : Continuous Fcomp := by
    have h1 : Continuous (fun z : unitInterval × FloerTime × Icc (-1 : ℝ) 1 =>
        H (z.1, halfMap z.2.2)) :=
      H.continuous.comp (continuous_fst.prod_mk (hhalf_cont.comp (continuous_snd.comp continuous_snd)))
    exact h1.eval (continuous_fst.comp continuous_snd)
  have heFcomp_uc : UniformContinuous (e ∘ Fcomp) :=
    CompactSpace.uniformContinuous_of_continuous (he.continuous.comp hFcomp_cont)
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuous_iff.1 heFcomp_uc (ε / 8) (by positivity)
  let secUnit : ℝ → unitInterval := fun s =>
    ⟨(floerCylSection s + 1) / 2,
      by linarith [(floerCylSection_mem s).1], by linarith [(floerCylSection_mem s).2]⟩
  have hsecUnit_cont : Continuous secUnit :=
    Continuous.subtype_mk ((continuous_floerCylSection.add continuous_const).div_const 2) _
  let F0 : ℝ × (FloerTime × ℝ) → T.M := fun z => H (clampUnit z.1, secUnit z.2.2) z.2.1
  have hF0_cont : Continuous F0 := by
    have h1 : Continuous (fun z : ℝ × (FloerTime × ℝ) => H (clampUnit z.1, secUnit z.2.2)) :=
      H.continuous.comp ((continuous_clampUnit.comp continuous_fst).prod_mk
        (hsecUnit_cont.comp (continuous_snd.comp continuous_snd)))
    exact h1.eval (continuous_fst.comp continuous_snd)
  have hF0_zero : ∀ z : FloerTime × ℝ, F0 (0, z) = U.u z := by
    intro z
    change H (clampUnit 0, secUnit z.2) z.1 = U.u z
    rw [clampUnit_zero, H.apply_zero]
    have h1 := congrArg (fun M : FloerCylinderMap T p q => M.u z)
      (FloerCylinderMap.ofLoopSpacePath_toLoopSpacePath U)
    have hmem : (floerCylSection z.2 + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(floerCylSection_mem z.2).1], by linarith [(floerCylSection_mem z.2).2]⟩
    change U.toLoopSpacePath.extend ((floerCylSection z.2 + 1) / 2) z.1 = U.u z at h1
    rw [Path.extend_extends _ hmem] at h1
    exact h1
  have hF0_one : ∀ z : FloerTime × ℝ, F0 (1, z) = V.u z := by
    intro z
    change H (clampUnit 1, secUnit z.2) z.1 = V.u z
    rw [clampUnit_one, H.apply_one]
    have h1 := congrArg (fun M : FloerCylinderMap T p q => M.u z)
      (FloerCylinderMap.ofLoopSpacePath_toLoopSpacePath V)
    have hmem : (floerCylSection z.2 + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(floerCylSection_mem z.2).1], by linarith [(floerCylSection_mem z.2).2]⟩
    change V.toLoopSpacePath.extend ((floerCylSection z.2 + 1) / 2) z.1 = V.u z at h1
    rw [Path.extend_extends _ hmem] at h1
    exact h1
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1
    (tendsto_floerCylSection_atTop.eventually (Metric.ball_mem_nhds 1 hη₀))
  obtain ⟨S₂, hS₂⟩ := eventually_atBot.1
    (tendsto_floerCylSection_atBot.eventually (Metric.ball_mem_nhds (-1) hη₀))
  obtain ⟨SU, hSU⟩ := hUconst
  obtain ⟨SV, hSV⟩ := hVconst
  let S₀ : ℝ := max (max (max S₁ (-S₂)) (max SU SV)) 1
  have hS₀1 : 1 ≤ S₀ := le_max_right _ _
  have hS₀_pos : ∀ τ (t : FloerTime) (s : ℝ), S₀ ≤ s →
      dist (e (F0 (τ, t, s))) (e (p.loop t)) < ε / 8 := by
    intro τ t s hs
    have hs1 : S₁ ≤ s := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hs
    have hmem : floerCylSection s ∈ Icc (-1 : ℝ) 1 :=
      ⟨(floerCylSection_mem s).1.le, (floerCylSection_mem s).2.le⟩
    have hpt : Fcomp (clampUnit τ, t, ⟨1, by norm_num⟩) = p.loop t := by
      change H (clampUnit τ, ⟨(1 + 1) / 2, _⟩) t = p.loop t
      have h1 : (⟨((1 : ℝ) + 1) / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      have hH1 : H (clampUnit τ, 1) = U.toLoopSpacePath 1 := H.prop' (clampUnit τ) 1 (Or.inr rfl)
      rw [h1, hH1, U.toLoopSpacePath.target]
      rfl
    have hEq : F0 (τ, t, s) = Fcomp (clampUnit τ, t, ⟨floerCylSection s, hmem⟩) := rfl
    rw [hEq, ← hpt]
    refine huc ?_
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Subtype.dist_eq]
    simpa [max_eq_right dist_nonneg] using hS₁ s hs1
  have hS₀_neg : ∀ τ (t : FloerTime) (s : ℝ), s ≤ -S₀ →
      dist (e (F0 (τ, t, s))) (e (q.loop t)) < ε / 8 := by
    intro τ t s hs
    have hs2 : s ≤ S₂ := by
      have : -S₂ ≤ S₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      linarith
    have hmem : floerCylSection s ∈ Icc (-1 : ℝ) 1 :=
      ⟨(floerCylSection_mem s).1.le, (floerCylSection_mem s).2.le⟩
    have hpt : Fcomp (clampUnit τ, t, ⟨-1, by norm_num⟩) = q.loop t := by
      change H (clampUnit τ, ⟨(-1 + 1) / 2, _⟩) t = q.loop t
      have h0 : (⟨((-1 : ℝ) + 1) / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
        Subtype.ext (by norm_num)
      have hH0 : H (clampUnit τ, 0) = U.toLoopSpacePath 0 := H.prop' (clampUnit τ) 0 (Or.inl rfl)
      rw [h0, hH0, U.toLoopSpacePath.source]
      rfl
    have hEq : F0 (τ, t, s) = Fcomp (clampUnit τ, t, ⟨floerCylSection s, hmem⟩) := rfl
    rw [hEq, ← hpt]
    refine huc ?_
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Subtype.dist_eq]
    simpa [max_eq_right dist_nonneg] using hS₂ s hs2
  obtain ⟨G, hG, hGper, hGnear⟩ :=
    exists_smooth_near3 (fun z => e (F0 z)) (he.continuous.comp hF0_cont) (S₀ + 1)
      (show 0 < ε / 8 by positivity)
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (s - S₀)
  have hχ0 : ∀ s, s ≤ S₀ → χ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s, S₀ + 1 ≤ s → χ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  let h0 : ℝ × PlaneCoord → EuclideanSpace ℝ (Fin N) := fun z =>
    χ (z.2 1) • e (p.loop (z.2 0 : FloerTime)) + χ (-(z.2 1)) • e (q.loop (z.2 0 : FloerTime)) +
      (1 - χ (z.2 1) - χ (-(z.2 1))) • G z
  have hh0_sm : ContDiff ℝ ∞ h0 := by
    have hcoord0 : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => z.2 0) :=
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).comp contDiff_snd
    have hcoord1 : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => z.2 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).comp contDiff_snd
    have hχs : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have hP : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => e (p.loop (z.2 0 : FloerTime))) :=
      (contMDiff_iff_contDiff.1 (he.comp p.smooth)).comp hcoord0
    have hQ : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => e (q.loop (z.2 0 : FloerTime))) :=
      (contMDiff_iff_contDiff.1 (he.comp q.smooth)).comp hcoord0
    exact (((hχs.comp hcoord1).smul hP).add ((hχs.comp hcoord1.neg).smul hQ)).add
      (((contDiff_const.sub (hχs.comp hcoord1)).sub (hχs.comp hcoord1.neg)).smul hG)
  have hh0_per : ∀ τ y, h0 (τ, y + planeDir 0) = h0 (τ, y) := fun τ y => by
    dsimp only [h0]
    rw [hGper τ y]
    simp [planeDir, EuclideanSpace.single_apply, AddCircle.coe_add_period]
  have hh0_near : ∀ τ y, τ ∈ Icc (-1 : ℝ) 1 → dist (h0 (τ, y)) (e (F0 (τ, cover y))) ≤ ε / 8 := by
    intro τ y hτ
    have hdec : h0 (τ, y) - e (F0 (τ, cover y)) =
        χ (y 1) • (e (p.loop (y 0 : FloerTime)) - e (F0 (τ, cover y))) +
        χ (-(y 1)) • (e (q.loop (y 0 : FloerTime)) - e (F0 (τ, cover y))) +
        (1 - χ (y 1) - χ (-(y 1))) • (G (τ, y) - e (F0 (τ, cover y))) := by
      simp only [h0]; module
    rw [dist_eq_norm, hdec]
    rcases le_or_lt S₀ (y 1) with hpos | hpos
    · have hm : χ (-(y 1)) = 0 := hχ0 _ (by linarith)
      rw [hm, zero_smul, add_zero, sub_zero]
      refine norm_cutoff_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_ fun hc => ?_
      · rw [← dist_eq_norm, dist_comm]
        exact (hS₀_pos τ (y 0 : FloerTime) (y 1) hpos).le
      · have : y 1 < S₀ + 1 := not_le.1 fun h' => by
          change χ (y 1) < 1 at hc; rw [hχ1 _ h'] at hc; exact lt_irrefl _ hc
        rw [← dist_eq_norm]
        exact hGnear τ y hτ (by rw [abs_of_nonneg (by linarith)]; linarith)
    · have hp0 : χ (y 1) = 0 := hχ0 _ (by linarith)
      rcases le_or_lt (y 1) (-S₀) with hneg | hneg
      · rw [hp0, zero_smul, zero_add, sub_zero]
        refine norm_cutoff_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_ fun hc => ?_
        · rw [← dist_eq_norm, dist_comm]
          exact (hS₀_neg τ (y 0 : FloerTime) (y 1) hneg).le
        · have : -(y 1) < S₀ + 1 := not_le.1 fun h' => by
            change χ (-(y 1)) < 1 at hc; rw [hχ1 _ h'] at hc; exact lt_irrefl _ hc
          rw [← dist_eq_norm]
          exact hGnear τ y hτ (by rw [abs_of_nonpos (by linarith)]; linarith)
      · have hm : χ (-(y 1)) = 0 := hχ0 _ (by linarith)
        rw [hp0, hm, zero_smul, zero_smul, zero_add, zero_add, sub_zero, sub_zero, one_smul,
          ← dist_eq_norm]
        exact hGnear τ y hτ (abs_le.2 ⟨by linarith, by linarith⟩)
  let η : ℝ := min (η₀ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_lt : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  let ψ0 : ℝ → ℝ := fun τ => Real.smoothTransition (1 - τ / η)
  let ψ1 : ℝ → ℝ := fun τ => Real.smoothTransition ((τ - (1 - η)) / η)
  have hψ0_1 : ∀ τ, τ ≤ 0 → ψ0 τ = 1 := fun τ hτ =>
    Real.smoothTransition.one_of_one_le (by have := div_nonpos_of_nonpos_of_nonneg hτ hη_pos.le; linarith)
  have hψ0_0 : ∀ τ, η ≤ τ → ψ0 τ = 0 := fun τ hτ =>
    Real.smoothTransition.zero_of_nonpos (by have := (one_le_div hη_pos).2 hτ; linarith)
  have hψ1_0 : ∀ τ, τ ≤ 1 - η → ψ1 τ = 0 := fun τ hτ =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη_pos.le)
  have hψ1_1 : ∀ τ, 1 ≤ τ → ψ1 τ = 1 := fun τ hτ =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη_pos).2 (by linarith))
  let h : ℝ × PlaneCoord → EuclideanSpace ℝ (Fin N) := fun z =>
    ψ0 z.1 • e (U.outward true z.2) + ψ1 z.1 • e (V.outward true z.2) +
      (1 - ψ0 z.1 - ψ1 z.1) • h0 z
  have hh_sm : ContDiff ℝ ∞ h := by
    have hψ0s : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => ψ0 z.1) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const η))).comp contDiff_fst
    have hψ1s : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => ψ1 z.1) :=
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)).comp contDiff_fst
    have hUs : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => e (U.outward true z.2)) :=
      (contMDiff_iff_contDiff.1 (he.comp hUsm)).comp contDiff_snd
    have hVs : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => e (V.outward true z.2)) :=
      (contMDiff_iff_contDiff.1 (he.comp hVsm)).comp contDiff_snd
    exact ((hψ0s.smul hUs).add (hψ1s.smul hVs)).add
      (((contDiff_const.sub hψ0s).sub hψ1s).smul hh0_sm)
  have hh_per : ∀ τ y, h (τ, y + planeDir 0) = h (τ, y) := fun τ y => by
    simp only [h, outward_true_periodic, hh0_per]
  have hh_thick : ∀ z : ℝ × PlaneCoord, h z ∈ thickening ε (range e) := by
    rintro ⟨τ, y⟩
    have hmem : ∀ a : T.M, dist (h (τ, y)) (e a) < ε → h (τ, y) ∈ thickening ε (range e) :=
      fun a ha => Metric.mem_thickening_iff.2 ⟨e a, mem_range_self a, ha⟩
    rcases le_or_lt τ 0 with hτ0 | hτ0
    · have : h (τ, y) = e (U.outward true y) := by
        simp [h, hψ0_1 τ hτ0, hψ1_0 τ (by linarith)]
      rw [this]; exact self_subset_thickening hε _ (mem_range_self _)
    · rcases le_or_lt 1 τ with hτ1 | hτ1
      · have : h (τ, y) = e (V.outward true y) := by
          simp [h, hψ0_0 τ (by linarith), hψ1_1 τ hτ1]
        rw [this]; exact self_subset_thickening hε _ (mem_range_self _)
      · refine hmem (F0 (τ, cover y)) (lt_of_le_of_lt ?_ (by linarith : ε / 8 < ε))
        have hτI : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hτ1.le⟩
        have hdec : h (τ, y) - e (F0 (τ, cover y)) =
            ψ0 τ • (e (U.outward true y) - e (F0 (τ, cover y))) +
            ψ1 τ • (e (V.outward true y) - e (F0 (τ, cover y))) +
            (1 - ψ0 τ - ψ1 τ) • (h0 (τ, y) - e (F0 (τ, cover y))) := by
          simp only [h]; module
        rw [dist_eq_norm, hdec]
        rcases le_or_lt τ η with h1 | h1
        · have hψ1z : ψ1 τ = 0 := hψ1_0 τ (by linarith)
          rw [hψ1z, zero_smul, add_zero, sub_zero]
          refine norm_cutoff_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_ fun _ => ?_
          · rw [← dist_eq_norm]
            have hUe : U.outward true y = F0 (0, cover y) := (hF0_zero (cover y)).symm
            rw [hUe]
            have hmem' : floerCylSection (y 1) ∈ Icc (-1 : ℝ) 1 :=
              ⟨(floerCylSection_mem _).1.le, (floerCylSection_mem _).2.le⟩
            refine (huc (a := (clampUnit 0, (y 0 : FloerTime), ⟨floerCylSection (y 1), hmem'⟩))
              (b := (clampUnit τ, (y 0 : FloerTime), ⟨floerCylSection (y 1), hmem'⟩)) ?_).le
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            change dist (max 0 (min 1 (0 : ℝ))) (max 0 (min 1 τ)) < η₀
            rw [Real.dist_eq, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_right le_rfl,
              min_eq_right hτ1.le, max_eq_right hτ0.le, zero_sub, abs_neg, abs_of_pos hτ0]
            exact h1.trans_lt hη_lt
          · rw [← dist_eq_norm]; exact hh0_near τ y hτI
        · have hψ0z : ψ0 τ = 0 := hψ0_0 τ h1.le
          rcases le_or_lt (1 - η) τ with h2 | h2
          · rw [hψ0z, zero_smul, zero_add, sub_zero]
            refine norm_cutoff_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_ fun _ => ?_
            · rw [← dist_eq_norm]
              have hVe : V.outward true y = F0 (1, cover y) := (hF0_one (cover y)).symm
              rw [hVe]
              have hmem' : floerCylSection (y 1) ∈ Icc (-1 : ℝ) 1 :=
                ⟨(floerCylSection_mem _).1.le, (floerCylSection_mem _).2.le⟩
              refine (huc (a := (clampUnit 1, (y 0 : FloerTime), ⟨floerCylSection (y 1), hmem'⟩))
                (b := (clampUnit τ, (y 0 : FloerTime), ⟨floerCylSection (y 1), hmem'⟩)) ?_).le
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              change dist (max 0 (min 1 (1 : ℝ))) (max 0 (min 1 τ)) < η₀
              rw [Real.dist_eq, min_eq_right le_rfl, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
                min_eq_right hτ1.le, max_eq_right hτ0.le, abs_of_nonneg (by linarith)]
              linarith
            · rw [← dist_eq_norm]; exact hh0_near τ y hτI
          · have hψ1z : ψ1 τ = 0 := hψ1_0 τ h2.le
            rw [hψ0z, hψ1z, zero_smul, zero_smul, zero_add, zero_add, sub_zero, sub_zero, one_smul,
              ← dist_eq_norm]
            exact hh0_near τ y hτI
  refine ⟨h, S₀, hS₀1, hh_sm, hh_per, hh_thick, ?_, ?_, ?_, ?_⟩
  · intro y; simp [h, hψ0_1 0 le_rfl, hψ1_0 0 (by linarith)]
  · intro y; simp [h, hψ0_0 1 (by linarith), hψ1_1 1 le_rfl]
  · intro τ y hy
    have hyabs : |y 1| = y 1 := abs_of_nonneg (by linarith)
    have hUp : U.outward true y = p.loop (y 0 : FloerTime) := by
      rw [hSU y (by have : SU ≤ S₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _); linarith),
        if_pos (by linarith)]
    have hVp : V.outward true y = p.loop (y 0 : FloerTime) := by
      rw [hSV y (by have : SV ≤ S₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _); linarith),
        if_pos (by linarith)]
    have hh0p : h0 (τ, y) = e (p.loop (y 0 : FloerTime)) := by
      simp only [h0, hχ1 (y 1) hy, hχ0 (-(y 1)) (by linarith), one_smul, zero_smul, add_zero,
        sub_self, sub_zero]
    simp only [h, hUp, hVp, hh0p]; module
  · intro τ y hy
    have hyabs : |y 1| = -(y 1) := abs_of_nonpos (by linarith)
    have hUq : U.outward true y = q.loop (y 0 : FloerTime) := by
      rw [hSU y (by have : SU ≤ S₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _); linarith),
        if_neg (by linarith)]
    have hVq : V.outward true y = q.loop (y 0 : FloerTime) := by
      rw [hSV y (by have : SV ≤ S₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _); linarith),
        if_neg (by linarith)]
    have hh0q : h0 (τ, y) = e (q.loop (y 0 : FloerTime)) := by
      simp only [h0, hχ1 (-(y 1)) (by linarith), hχ0 (y 1) (by linarith), one_smul, zero_smul,
        zero_add, add_zero, sub_self, sub_zero]
    simp only [h, hUq, hVq, hh0q]; module

theorem smooth_homotopy_of_class
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (U V : FloerCylinderMap T p q)
    (hUw : U.weighted k δ)
    (hUsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true))
    (hVsm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (V.outward true))
    (hUconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hVconst : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      V.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (hclass : floerRelativeClass U = floerRelativeClass V) :
    ∃ (W : ℝ → FloerCylinderMap T p q) (S₀ : ℝ),
      1 ≤ S₀ ∧ W 0 = U ∧ W 1 = V ∧
      (∀ τ, (W τ).weighted k δ) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
        (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2) ∧
      (∀ τ y, S₀ + 1 ≤ |y 1| →
        (W τ).outward true y =
          if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  obtain ⟨N, e, ε, r, hε, he, hre, hr⟩ :=
    exists_smooth_retraction_mdiff (M := T.M) T.I T.boundaryless
  obtain ⟨h, S₀, hS₀1, hh_sm, hh_per, hh_thick, hh0, hh1, hhp, hhq⟩ :=
    exists_euclidean_homotopy U V hUsm hVsm hUconst hVconst hclass hε he
  have hP : ∀ τ s, Function.Periodic (fun a => h (τ, pt a s)) 1 := fun τ s a => by
    change h (τ, pt (a + 1) s) = h (τ, pt a s)
    rw [pt_add_one, hh_per]
  let Hlift : ℝ → FloerTime × ℝ → EuclideanSpace ℝ (Fin N) :=
    fun τ z => (hP τ z.2).lift z.1
  have hHcover : ∀ τ y, Hlift τ (cover y) = h (τ, y) := fun τ y => by
    change (hP τ (y 1)).lift ((y 0 : ℝ) : FloerTime) = h (τ, y)
    rw [Function.Periodic.lift_coe, pt_eta]
  have hHcont : ∀ τ, Continuous (Hlift τ) := fun τ => by
    have hq : IsOpenQuotientMap (Prod.map (fun a : ℝ => (a : FloerTime)) (id : ℝ → ℝ)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
    refine hq.continuous_comp_iff.1 ?_
    have : Hlift τ ∘ Prod.map (fun a : ℝ => (a : FloerTime)) (id : ℝ → ℝ) =
        fun z : ℝ × ℝ => h (τ, pt z.1 z.2) := by
      funext z; exact Function.Periodic.lift_coe (hP τ z.2) z.1
    rw [this]
    exact hh_sm.continuous.comp (continuous_const.prod_mk continuous_pt)
  have hsur : ∀ z : FloerTime × ℝ, ∃ y, cover y = z := fun z => by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z.1
    exact ⟨pt a z.2, Prod.ext ha rfl⟩
  have hHthick : ∀ τ z, Hlift τ z ∈ thickening ε (range e) := fun τ z => by
    obtain ⟨y, rfl⟩ := hsur z; rw [hHcover]; exact hh_thick (τ, y)
  have hHp : ∀ τ (t : FloerTime) (s : ℝ), S₀ + 1 ≤ s → r (Hlift τ (t, s)) = p.loop t := by
    intro τ t s hs
    obtain ⟨y, hy⟩ := hsur (t, s)
    have h0' : (y 0 : FloerTime) = t := congrArg Prod.fst hy
    have h1' : y 1 = s := congrArg Prod.snd hy
    rw [← hy, hHcover, hhp τ y (h1'.symm ▸ hs), h0', hre]
  have hHm : ∀ τ (t : FloerTime) (s : ℝ), s ≤ -(S₀ + 1) → r (Hlift τ (t, s)) = q.loop t := by
    intro τ t s hs
    obtain ⟨y, hy⟩ := hsur (t, s)
    have h0' : (y 0 : FloerTime) = t := congrArg Prod.fst hy
    have h1' : y 1 = s := congrArg Prod.snd hy
    rw [← hy, hHcover, hhq τ y (h1'.symm ▸ hs), h0', hre]
  let W : ℝ → FloerCylinderMap T p q := fun τ =>
    { u := ⟨fun z => r (Hlift τ z), hr.continuousOn.comp_continuous (hHcont τ) (hHthick τ)⟩
      negative := by
        intro O _ hγ
        filter_upwards [eventually_le_atBot (-(S₀ + 1))] with s hs t
        change (r (Hlift τ (unitCircleToAngle.symm t, s)), t) ∈ O
        rw [hHm τ _ s hs]; exact hγ t
      positive := by
        intro O _ hγ
        filter_upwards [eventually_ge_atTop (S₀ + 1)] with s hs t
        change (r (Hlift τ (unitCircleToAngle.symm t, s)), t) ∈ O
        rw [hHp τ _ s hs]; exact hγ t }
  have hWo : ∀ τ y, (W τ).outward true y = r (h (τ, y)) := fun τ y => by
    change r (Hlift τ (cover y)) = r (h (τ, y))
    rw [hHcover]
  have hWsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2) := by
    have : (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2) = r ∘ h :=
      funext fun z => hWo z.1 z.2
    rw [this]
    exact hr.comp_contMDiff (contMDiff_prod_of_contDiff hh_sm) hh_thick
  have hW0 : W 0 = U := by
    have hu : (W 0).u = U.u := by
      refine ContinuousMap.ext fun z => ?_
      obtain ⟨y, rfl⟩ := hsur z
      change r (Hlift 0 (cover y)) = U.u (cover y)
      rw [hHcover, hh0, hre]; rfl
    cases W0_eq : W 0
    cases U
    simp only [W0_eq] at hu
    cases hu; rfl
  have hW1 : W 1 = V := by
    have hu : (W 1).u = V.u := by
      refine ContinuousMap.ext fun z => ?_
      obtain ⟨y, rfl⟩ := hsur z
      change r (Hlift 1 (cover y)) = V.u (cover y)
      rw [hHcover, hh1, hre]; rfl
    cases W1_eq : W 1
    cases V
    simp only [W1_eq] at hu
    cases hu; rfl
  have hWconst_end : ∀ τ (b : Bool) (y : PlaneCoord), S₀ + 1 ≤ y 1 →
      (W τ).outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
    intro τ b y hy
    cases b
    · change r (Hlift τ ((y 0 : FloerTime), -(y 1))) = q.loop (y 0 : FloerTime)
      exact hHm τ _ _ (by linarith)
    · change r (Hlift τ ((y 0 : FloerTime), y 1)) = p.loop (y 0 : FloerTime)
      exact hHp τ _ _ hy
  have hWw : ∀ τ, (W τ).weighted k δ := by
    intro τ
    have hsmτ : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((W τ).outward true) :=
      hWsm.comp (contMDiff_const.prod_mk contMDiff_id)
    refine ⟨?_, fun b => ?_⟩
    · intro x0 V' hV' hK hin n e' i
      have hO' : IsOpen ((W τ).outward true ⁻¹' (extChartAt T.I x0).source) :=
        (isOpen_extChartAt_source x0).preimage hsmτ.continuous
      refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
        hV' hO' hK subset_closure hin (fun m => ?_) k
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞
          (extChartAt T.I x0 ∘ (W τ).outward true)
          ((W τ).outward true ⁻¹' (extChartAt T.I x0).source) :=
        contMDiffOn_extChartAt.comp hsmτ.contMDiffOn (fun y hy => by
          rw [mem_preimage, extChartAt_source] at hy; exact hy)
      have h2 := contMDiffOn_iff_contDiffOn.1 h1
      have h3 : ContDiff ℝ ∞ (fun v : T.E => e' v i) := (contDiff_apply ℝ ℝ i).comp e'.contDiff
      exact (h3.comp_contDiffOn h2).of_le (mod_cast le_top)
    · obtain ⟨A, N0, hN0, -⟩ := hUw.2 b
      refine ⟨A, max N0 (S₀ + 1), le_trans hN0 (le_max_left _ _), fun y hy => ?_, ?_⟩
      · rw [hWconst_end τ b y ((le_max_right _ _).trans hy), ← A.center]
        exact (A.log_exp _ 0 (A.zero _)).1
      · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, by simp⟩
        refine chartWeakDerivWord_zero _ _ ?_
        have hms : MeasurableSet (endStrip (max N0 (S₀ + 1))) :=
          (isOpen_lt continuous_const (continuous_coord 1)).measurableSet
        refine (ae_restrict_mem hms).mono fun y hy => ?_
        have hy' : S₀ + 1 ≤ y 1 := ((le_max_right _ _).trans_lt hy).le
        change A.log (y 0 : FloerTime) ((W τ).outward b y) i = 0
        rw [hWconst_end τ b y hy', FloerTube.log_center]
        rfl
  refine ⟨W, S₀, hS₀1, hW0, hW1, hWw, hWsm, fun τ y hy => ?_⟩
  by_cases h0' : 0 ≤ y 1
  · rw [if_pos h0']; exact hWconst_end τ true y (by rwa [abs_of_nonneg h0'] at hy)
  · rw [if_neg h0']
    change r (Hlift τ ((y 0 : FloerTime), y 1)) = q.loop (y 0 : FloerTime)
    have : S₀ + 1 ≤ -(y 1) := by rwa [abs_of_neg (not_le.1 h0')] at hy
    exact hHm τ _ _ (by linarith)

/-! ### Continuity of `τ ↦ (P, W τ)` in `FloerStage.standard` -/

set_option maxHeartbeats 800000 in
private theorem isOpen_core_preimage
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    (W : ℝ → FloerCylinderMap T p q)
    (hWsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2))
    (a : FloerCylinderMap T p q) (x : T.M) (V : Set PlaneCoord) (ho : IsOpen V)
    (hc : IsCompact (closure V)) (n : ℕ) (e : T.E ≃L[ℝ] Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {τ : ℝ | (W τ).inPatch x V ∧
      ∀ i : Fin n, chartSobolevENorm V k 2 (fun y => (W τ).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε} := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  rw [isOpen_iff_mem_nhds]
  intro τ₀ hτ₀
  rcases hτ₀ with ⟨hin₀, hnorm₀⟩
  have hopenW : IsOpen {z : ℝ × PlaneCoord | (W z.1).outward true z.2 ∈ (extChartAt T.I x).source} :=
    (isOpen_extChartAt_source x).preimage hWsm.continuous
  have hsubW : ({τ₀} : Set ℝ) ×ˢ closure V ⊆
      {z : ℝ × PlaneCoord | (W z.1).outward true z.2 ∈ (extChartAt T.I x).source} := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    dsimp only at hτ hy
    rw [mem_singleton_iff.1 hτ]
    exact hin₀ hy
  obtain ⟨I, O, hIo, hOo, hτ₀I, hVO, hIOsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc hopenW hsubW
  have hI_nhds : I ∈ 𝓝 τ₀ := hIo.mem_nhds (hτ₀I (mem_singleton τ₀))
  have hdiff_sm : ∀ i : Fin n,
      ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => (W z.1).coord x e z.2 i - (W τ₀).coord x e z.2 i)
        (I ×ˢ O) := by
    intro i
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, T.E) ∞
        (fun z : ℝ × PlaneCoord => extChartAt T.I x ((W z.1).outward true z.2)) (I ×ˢ O) :=
      contMDiffOn_extChartAt.comp hWsm.contMDiffOn (fun z hz => by
        have := hIOsub hz; rwa [mem_setOf_eq, extChartAt_source] at this)
    have h1' : ContDiffOn ℝ ∞
        (fun z : ℝ × PlaneCoord => extChartAt T.I x ((W z.1).outward true z.2)) (I ×ˢ O) :=
      contDiffOn_of_contMDiffOn_prod h1
    have h2 : ContDiffOn ℝ ∞
        (fun z : ℝ × PlaneCoord => e (extChartAt T.I x ((W z.1).outward true z.2)) i) (I ×ˢ O) :=
      ((contDiff_apply ℝ ℝ i).comp e.contDiff).comp_contDiffOn h1'
    have h3 : ContDiffOn ℝ ∞
        (fun z : ℝ × PlaneCoord => e (extChartAt T.I x ((W τ₀).outward true z.2)) i) (I ×ˢ O) :=
      h2.comp (contDiff_const.prod contDiff_snd).contDiffOn
        (fun z hz => ⟨hτ₀I (mem_singleton τ₀), hz.2⟩)
    exact h2.sub h3
  have hVfin : volume V < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hc.measure_lt_top
  have hev_i : ∀ i : Fin n, ∀ᶠ τ in 𝓝 τ₀,
      chartSobolevENorm V k 2 (fun y => (W τ).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε := by
    intro i
    have hi₀ : chartSobolevENorm V k 2 (fun y => (W τ₀).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε :=
      hnorm₀ i
    have hpow_lt : chartSobolevNormPow V k 2 (fun y => (W τ₀).coord x e y i - a.coord x e y i) <
        (ENNReal.ofReal ε) ^ (2 : ℝ) := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      unfold chartSobolevENorm at hi₀
      rw [h2] at hi₀
      have hlt := ENNReal.rpow_lt_rpow hi₀ (show (0 : ℝ) < 2 by norm_num)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hlt
      exact hlt
    have hexG : ∃ G₀ : ℕ × ℕ → PlaneCoord → ℝ,
        HasChartWeakJet V k 2 (fun y => (W τ₀).coord x e y i - a.coord x e y i) G₀ ∧
        chartJetNormPow V k 2 G₀ < (ENNReal.ofReal ε) ^ (2 : ℝ) := by
      unfold chartSobolevNormPow at hpow_lt
      obtain ⟨G₀, hG₀⟩ := iInf_lt_iff.1 hpow_lt
      obtain ⟨hjet, hlt⟩ := iInf_lt_iff.1 hG₀
      exact ⟨G₀, hjet, hlt⟩
    obtain ⟨G₀, hG₀jet, hG₀lt⟩ := hexG
    have hG₀fin : chartJetNormPow V k 2 G₀ ≠ ⊤ :=
      ne_top_of_lt (hG₀lt.trans_le (le_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hε2_eq : (ENNReal.ofReal ε) ^ (2 : ℝ) = ENNReal.ofReal (ε ^ 2) := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hε.le 2]
    rw [hε2_eq] at hG₀lt
    let A₀ : ℝ := (chartJetNormPow V k 2 G₀).toReal
    have hA₀_lt : A₀ < ε ^ 2 := by
      have := (ENNReal.toReal_lt_toReal hG₀fin ENNReal.ofReal_ne_top).2 hG₀lt
      rwa [ENNReal.toReal_ofReal hε2_pos.le] at this
    have hA₀_nn : 0 ≤ A₀ := ENNReal.toReal_nonneg
    let gap : ℝ := ε ^ 2 - A₀
    have hgap : 0 < gap := sub_pos.mpr hA₀_lt
    let c : ℝ := gap / (2 * (A₀ + 1))
    have hc_pos : 0 < c := div_pos hgap (by positivity)
    have hc_mul : (1 + c) * A₀ < ε ^ 2 - gap / 2 := by
      have : c * A₀ < gap / 2 := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      dsimp only [gap] at this ⊢
      linarith
    let Nidx : ℕ := (chartMultiIndices k).card + 1
    let Vvol : ℝ := (volume V).toReal + 1
    have hVvol_pos : 0 < Vvol := by positivity
    let η_val : ℝ := Real.sqrt (gap / (4 * (1 + c⁻¹) * (Nidx : ℝ) * Vvol))
    have hη_val_pos : 0 < η_val := Real.sqrt_pos.2 (by positivity)
    have hderiv_small : ∀ ab ∈ chartMultiIndices k, ∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ closure V,
        |chartWordDeriv (chartDirectionWord ab)
          (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i) y| ≤ η_val := by
      intro ab _
      have hcont_w := (contDiffOn_chartWordDeriv_param hIo hOo (hdiff_sm i)
        (chartDirectionWord ab)).continuousOn
      let g : ℝ × PlaneCoord → ℝ := fun z =>
        chartWordDeriv (chartDirectionWord ab)
          (fun y => (W z.1).coord x e y i - (W τ₀).coord x e y i) z.2
      have hg0 : ∀ y ∈ closure V, g (τ₀, y) = 0 := fun y _ => by
        have hzero : (fun y => (W τ₀).coord x e y i - (W τ₀).coord x e y i) = (0 : PlaneCoord → ℝ) := by
          funext y; simp
        change chartWordDeriv (chartDirectionWord ab)
          (fun y => (W τ₀).coord x e y i - (W τ₀).coord x e y i) y = 0
        rw [hzero]
        exact chartWordDeriv_zero_fun _ y
      have hopen_small : IsOpen {z : ℝ × PlaneCoord | z ∈ I ×ˢ O ∧ |g z| < η_val} :=
        (continuous_abs.comp_continuousOn hcont_w).isOpen_inter_preimage (hIo.prod hOo) (isOpen_Iio (a := η_val))
      have hsub_small : ({τ₀} : Set ℝ) ×ˢ closure V ⊆ {z | z ∈ I ×ˢ O ∧ |g z| < η_val} := by
        rintro ⟨τ, y⟩ ⟨hτ, hy⟩
        dsimp only at hτ hy
        rw [mem_singleton_iff.1 hτ]
        exact ⟨⟨hτ₀I (mem_singleton τ₀), hVO hy⟩, by rw [hg0 y hy, abs_zero]; exact hη_val_pos⟩
      obtain ⟨J, _, hJo, _, hτ₀J, hVJ, hJsub⟩ :=
        generalized_tube_lemma isCompact_singleton hc hopen_small hsub_small
      filter_upwards [hJo.mem_nhds (hτ₀J (mem_singleton τ₀))] with τ hτ y hy
      exact (hJsub (Set.mk_mem_prod hτ (hVJ hy))).2.le
    have hderiv_all : ∀ᶠ τ in 𝓝 τ₀, ∀ ab ∈ chartMultiIndices k, ∀ y ∈ closure V,
        |chartWordDeriv (chartDirectionWord ab)
          (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i) y| ≤ η_val :=
      (Finset.eventually_all (chartMultiIndices k)).2 hderiv_small
    filter_upwards [hI_nhds, hderiv_all] with τ hτI hτderiv
    have hfτ_sm : ContDiffOn ℝ ∞ (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i) O :=
      (hdiff_sm i).comp (contDiff_const.prod contDiff_id).contDiffOn (fun y hy => ⟨hτI, hy⟩)
    have hfτ_smV : ContDiffOn ℝ ∞ (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i) V :=
      hfτ_sm.mono (subset_closure.trans hVO)
    let Hτ : ℕ × ℕ → PlaneCoord → ℝ := fun ab =>
      chartWordDeriv (chartDirectionWord ab) (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i)
    have hHτ_jet : HasChartWeakJet V k 2
        (fun y => (W τ).coord x e y i - (W τ₀).coord x e y i) Hτ := by
      intro ab hab
      obtain ⟨hsm, hwk⟩ := smoothWordWeakOn ho hfτ_smV (chartDirectionWord ab)
      refine ⟨hwk, ?_⟩
      have hbd : ∀ᵐ y ∂(volume.restrict V), ‖Hτ ab y‖ ≤ η_val := by
        refine (ae_restrict_mem ho.measurableSet).mono fun y hy => ?_
        exact hτderiv ab hab y (subset_closure hy)
      haveI : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hVfin⟩
      exact Memℒp.of_bound (hsm.continuousOn.aestronglyMeasurable ho.measurableSet) η_val hbd
    have hsum_eq : (fun y => (W τ).coord x e y i - a.coord x e y i) =
        fun y => ((W τ₀).coord x e y i - a.coord x e y i) +
          ((W τ).coord x e y i - (W τ₀).coord x e y i) := by
      funext y; ring
    have hsum_jet : HasChartWeakJet V k 2
        (fun y => (W τ).coord x e y i - a.coord x e y i) (fun ab y => G₀ ab y + Hτ ab y) := by
      intro ab hab
      rw [hsum_eq]
      exact ⟨chartWeakDerivWord_add ho _ (hG₀jet ab hab).1 (hHτ_jet ab hab).1,
        (hG₀jet ab hab).2.add (hHτ_jet ab hab).2⟩
    have hcoe_sq : ∀ r : ℝ, (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
      rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      congr 1; simp [Real.norm_eq_abs, sq_abs]
    have hpow_le : chartJetNormPow V k 2 (fun ab y => G₀ ab y + Hτ ab y) ≤
        ENNReal.ofReal (1 + c) * chartJetNormPow V k 2 G₀ +
        ENNReal.ofReal (1 + c⁻¹) * chartJetNormPow V k 2 Hτ := by
      unfold chartJetNormPow
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hG₀m : AEMeasurable (fun y => ENNReal.ofReal (1 + c) * (‖G₀ ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
          (volume.restrict V) :=
        ((hG₀jet ab hab).2.aestronglyMeasurable.enorm.pow_const _).const_mul _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' hG₀m]
      refine lintegral_mono fun y => ?_
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2r, hcoe_sq, hcoe_sq, hcoe_sq,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + c),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + c⁻¹),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact sq_add_le_young hc_pos (G₀ ab y) (Hτ ab y)
    have hHτ_pow : chartJetNormPow V k 2 Hτ ≤
        ENNReal.ofReal ((chartMultiIndices k).card * η_val ^ 2 * (volume V).toReal) := by
      unfold chartJetNormPow
      have hterm : ∀ ab ∈ chartMultiIndices k,
          ∫⁻ y in V, (‖Hτ ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal ≤
            ENNReal.ofReal (η_val ^ 2) * volume V := by
        intro ab hab
        calc ∫⁻ y in V, (‖Hτ ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal
            ≤ ∫⁻ _ in V, ENNReal.ofReal (η_val ^ 2) := by
              refine setLIntegral_mono_ae' ho.measurableSet (Eventually.of_forall fun y hy => ?_)
              have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
              rw [h2r, hcoe_sq]
              exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (by
                rw [abs_of_pos hη_val_pos]
                exact hτderiv ab hab y (subset_closure hy)))
          _ = ENNReal.ofReal (η_val ^ 2) * volume V := by
              rw [setLIntegral_const]
      calc ∑ ab ∈ chartMultiIndices k, ∫⁻ y in V, (‖Hτ ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (η_val ^ 2) * volume V :=
            Finset.sum_le_sum hterm
        _ = (chartMultiIndices k).card * (ENNReal.ofReal (η_val ^ 2) * volume V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((chartMultiIndices k).card * η_val ^ 2 * (volume V).toReal) := by
            have hVeq : volume V = ENNReal.ofReal (volume V).toReal := (ENNReal.ofReal_toReal hVfin.ne).symm
            rw [hVeq, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (sq_nonneg η_val), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            congr 1; ring
    have htotal_lt : chartJetNormPow V k 2 (fun ab y => G₀ ab y + Hτ ab y) <
        ENNReal.ofReal (ε ^ 2) := by
      refine lt_of_le_of_lt (hpow_le.trans (add_le_add_left (mul_le_mul_left' hHτ_pow _) _)) ?_
      have hG₀eq : chartJetNormPow V k 2 G₀ = ENNReal.ofReal A₀ := (ENNReal.ofReal_toReal hG₀fin).symm
      rw [hG₀eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff hε2_pos).2 ?_
      have hηsq : η_val ^ 2 = gap / (4 * (1 + c⁻¹) * (Nidx : ℝ) * Vvol) :=
        Real.sq_sqrt (by positivity)
      have h2nd : (1 + c⁻¹) * ((chartMultiIndices k).card * η_val ^ 2 * (volume V).toReal) ≤ gap / 4 := by
        rw [hηsq]
        have hcard : ((chartMultiIndices k).card : ℝ) ≤ (Nidx : ℝ) := by
          dsimp only [Nidx]; push_cast; linarith
        have hvol : (volume V).toReal ≤ Vvol := by dsimp only [Vvol]; linarith
        have hpos1 : 0 < 1 + c⁻¹ := by positivity
        have hpos2 : 0 < (Nidx : ℝ) := by positivity
        have h1 : (1 + c⁻¹) * ((chartMultiIndices k).card *
            (gap / (4 * (1 + c⁻¹) * (Nidx : ℝ) * Vvol)) * (volume V).toReal) ≤
            (1 + c⁻¹) * ((Nidx : ℝ) *
            (gap / (4 * (1 + c⁻¹) * (Nidx : ℝ) * Vvol)) * Vvol) := by
          gcongr
        refine h1.trans_eq ?_
        field_simp [hpos1.ne', hpos2.ne', hVvol_pos.ne']
        ring
      linarith
    unfold chartSobolevENorm
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2r]
    have hinf : chartSobolevNormPow V k 2 (fun y => (W τ).coord x e y i - a.coord x e y i) <
        ENNReal.ofReal (ε ^ 2) :=
      lt_of_le_of_lt (iInf₂_le (fun ab y => G₀ ab y + Hτ ab y) hsum_jet) htotal_lt
    have hpow_r := ENNReal.rpow_lt_rpow hinf (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← hε2_eq, ← ENNReal.rpow_mul] at hpow_r
    norm_num at hpow_r
    exact hpow_r
  have hev_all : ∀ᶠ τ in 𝓝 τ₀, ∀ i : Fin n,
      chartSobolevENorm V k 2 (fun y => (W τ).coord x e y i - a.coord x e y i) < ENNReal.ofReal ε :=
    ((Finset.eventually_all Finset.univ).2 (fun i _ => hev_i i)).mono (fun τ h i => h i (Finset.mem_univ i))
  filter_upwards [hI_nhds, hev_all] with τ hτI hτn
  exact ⟨fun y hy => hIOsub (show (τ, y) ∈ I ×ˢ O from ⟨hτI, hVO hy⟩), hτn⟩

set_option maxHeartbeats 800000 in
private theorem isOpen_tail_preimage
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (W : ℝ → FloerCylinderMap T p q) (S₀ : ℝ) (hS₀ : 1 ≤ S₀)
    (hWsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2))
    (hWconst : ∀ τ y, S₀ + 1 ≤ |y 1| →
      (W τ).outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (a : FloerCylinderMap T p q) (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    (N : ℝ) (hN : 0 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {τ : ℝ | (∀ y : PlaneCoord, N ≤ y 1 → (W τ).outward b y ∈ A.image (y 0 : FloerTime)) ∧
      ∃ G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ,
        (∀ i ab, ab ∈ chartMultiIndices k →
          chartWeakDerivWord (endStrip N) (chartDirectionWord ab)
            (fun y => (W τ).logAt b A y i - a.logAt b A y i) (G i ab) ∧
          (∀ y : PlaneCoord, G i ab (y + planeDir 0) = G i ab y) ∧
          AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N))) ∧
        (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
          ENNReal.ofReal (ε ^ 2)} := by
  letI := T.σ.manifold
  haveI := T.σ.finite
  rw [isOpen_iff_mem_nhds]
  intro τ₀ hτ₀
  rcases hτ₀ with ⟨hin₀, G₀, hG₀, hG₀lt⟩
  let reflL : PlaneCoord →ₗ[ℝ] PlaneCoord :=
    { toFun := fun y => pt (y 0) (if b then y 1 else -(y 1))
      map_add' := fun y₁ y₂ => by
        ext i; fin_cases i <;> cases b <;> simp [pt, neg_add, add_comm]
      map_smul' := fun r y => by
        ext i; fin_cases i <;> cases b <;> simp [pt] }
  have hWsm_b : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord => (W z.1).outward b z.2) := by
    have heq : (fun z : ℝ × PlaneCoord => (W z.1).outward b z.2) =
        (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2) ∘
        (fun z : ℝ × PlaneCoord => (z.1, reflL.toContinuousLinearMap z.2)) := by
      funext ⟨τ, y⟩; cases b <;> simp [FloerCylinderMap.outward, reflL, pt]
    rw [heq]
    exact hWsm.comp (contMDiff_fst.prod_mk (reflL.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd))
  have hWconst_b : ∀ τ y, S₀ + 1 ≤ y 1 →
      (W τ).outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
    intro τ y hy
    cases b
    · have h1 := hWconst τ (pt (y 0) (-(y 1))) (by
        change S₀ + 1 ≤ |-(y 1)|; rw [abs_neg, abs_of_nonneg (by linarith)]; exact hy)
      rw [if_neg (by change ¬ (0 : ℝ) ≤ -(y 1); linarith)] at h1
      simpa [FloerCylinderMap.outward, floerOrbitAt, pt] using h1
    · have h1 := hWconst τ y (by rw [abs_of_nonneg (by linarith)]; exact hy)
      rw [if_pos (by linarith)] at h1
      simpa [FloerCylinderMap.outward, floerOrbitAt] using h1
  let M : ℝ := max N (S₀ + 1)
  let K : Set PlaneCoord := (fun z : ℝ × ℝ => pt z.1 z.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc N M)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image continuous_pt
  have hopenA : IsOpen {z : ℝ × PlaneCoord | (W z.1).outward b z.2 ∈ A.image (z.2 0 : FloerTime)} := by
    have hmap : Continuous (fun z : ℝ × PlaneCoord => (z.2 0, (W z.1).outward b z.2)) :=
      ((continuous_coord 0).comp continuous_snd).prod_mk hWsm_b.continuous
    exact A.openImage.preimage hmap
  have hsubA : ({τ₀} : Set ℝ) ×ˢ K ⊆
      {z : ℝ × PlaneCoord | (W z.1).outward b z.2 ∈ A.image (z.2 0 : FloerTime)} := by
    rintro ⟨τ, y⟩ ⟨hτ, ⟨⟨a0, s0⟩, ⟨_, hs0⟩, rfl⟩⟩
    dsimp only at hτ
    rw [mem_singleton_iff.1 hτ]
    exact hin₀ (pt a0 s0) hs0.1
  obtain ⟨I, O₁, hIo, hO₁o, hτ₀I, hKO₁, hIO₁⟩ :=
    generalized_tube_lemma isCompact_singleton hKc hopenA hsubA
  have hI_nhds : I ∈ 𝓝 τ₀ := hIo.mem_nhds (hτ₀I (mem_singleton τ₀))
  have hpt_pre : IsOpen ((fun z : ℝ × ℝ => pt z.1 z.2) ⁻¹' O₁) := hO₁o.preimage continuous_pt
  have hsub_pt : Icc (0 : ℝ) 1 ×ˢ Icc N M ⊆ (fun z : ℝ × ℝ => pt z.1 z.2) ⁻¹' O₁ :=
    fun z hz => hKO₁ ⟨z, hz, rfl⟩
  obtain ⟨U0, U1, hU0o, hU1o, hI0U0, hNMU1, hUsub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hpt_pre hsub_pt
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r : ℝ, 0 < r ∧ Ioo (N - r) (M + r) ⊆ U1 := by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU1o N (hNMU1 (left_mem_Icc.2 (le_max_left _ _)))
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hU1o M (hNMU1 (right_mem_Icc.2 (le_max_left _ _)))
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s hs => ?_⟩
    by_cases h1 : s < N
    · exact hball₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [hs.1, min_le_left r₁ r₂])
    · by_cases h2 : M < s
      · exact hball₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2, min_le_right r₁ r₂])
      · exact hNMU1 ⟨not_lt.1 h1, not_lt.1 h2⟩
  let O : Set PlaneCoord := endStrip (N - r)
  have hOo : IsOpen O := isOpen_lt continuous_const (continuous_coord 1)
  have hIO : ∀ τ ∈ I, ∀ y ∈ O, (W τ).outward b y ∈ A.image (y 0 : FloerTime) := by
    intro τ hτ y hy
    by_cases hbig : S₀ + 1 ≤ y 1
    · rw [hWconst_b τ y hbig, ← A.center]
      exact (A.log_exp _ 0 (A.zero _)).1
    · let a0 : ℝ := Int.fract (y 0)
      have ha0 : a0 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hy1 : y 1 ∈ Ioo (N - r) (M + r) := ⟨hy, by have : S₀ + 1 ≤ M := le_max_right _ _; linarith⟩
      have hmemO₁ : pt a0 (y 1) ∈ O₁ := hUsub (show (a0, y 1) ∈ U0 ×ˢ U1 from ⟨hI0U0 ha0, hr_sub hy1⟩)
      have hres := hIO₁ (show (τ, pt a0 (y 1)) ∈ I ×ˢ O₁ from ⟨hτ, hmemO₁⟩)
      have hcoe : (a0 : FloerTime) = (y 0 : FloerTime) := by
        change ((y 0 - ↑⌊y 0⌋ : ℝ) : FloerTime) = (y 0 : FloerTime)
        have hz : ((⌊y 0⌋ : ℝ) : FloerTime) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨⌊y 0⌋, by simp⟩
        rw [AddCircle.coe_sub, hz, sub_zero]
      have hout : (W τ).outward b (pt a0 (y 1)) = (W τ).outward b y := by
        simp [FloerCylinderMap.outward, pt, hcoe]
      rw [← hcoe, ← hout]
      exact hres
  have hdiff_sm : ∀ i : Fin A.n,
      ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => (W z.1).logAt b A z.2 i - (W τ₀).logAt b A z.2 i)
        (I ×ˢ O) := by
    intro i
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, Fin A.n → ℝ) ∞
        (fun z : ℝ × PlaneCoord => A.log (z.2 0 : FloerTime) ((W z.1).outward b z.2)) (I ×ˢ O) := by
      have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × PlaneCoord => (z.2 0, (W z.1).outward b z.2)) :=
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff).comp
          contMDiff_snd).prod_mk hWsm_b
      exact A.smoothLog.comp hpair.contMDiffOn (fun z hz => hIO z.1 hz.1 z.2 hz.2)
    have h1' : ContDiffOn ℝ ∞
        (fun z : ℝ × PlaneCoord => A.log (z.2 0 : FloerTime) ((W z.1).outward b z.2)) (I ×ˢ O) :=
      contDiffOn_of_contMDiffOn_prod h1
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => (W z.1).logAt b A z.2 i) (I ×ˢ O) :=
      (contDiff_apply ℝ ℝ i).comp_contDiffOn h1'
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => (W τ₀).logAt b A z.2 i) (I ×ˢ O) :=
      h2.comp (contDiff_const.prod contDiff_snd).contDiffOn
        (fun z hz => ⟨hτ₀I (mem_singleton τ₀), hz.2⟩)
    exact h2.sub h3
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  let I0 : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
    ENNReal.ofReal ((G₀ i ab y) ^ 2 * Real.exp (2 * δ * y 1))
  have hI0fin : I0 ≠ ⊤ := ne_top_of_lt (hG₀lt.trans_le (le_of_lt ENNReal.ofReal_lt_top))
  let A₀ : ℝ := I0.toReal
  have hA₀_lt : A₀ < ε ^ 2 := by
    have := (ENNReal.toReal_lt_toReal hI0fin ENNReal.ofReal_ne_top).2 hG₀lt
    rwa [ENNReal.toReal_ofReal hε2_pos.le] at this
  have hA₀_nn : 0 ≤ A₀ := ENNReal.toReal_nonneg
  let gap : ℝ := ε ^ 2 - A₀
  have hgap : 0 < gap := sub_pos.mpr hA₀_lt
  let c : ℝ := gap / (2 * (A₀ + 1))
  have hc_pos : 0 < c := div_pos hgap (by positivity)
  have hc_mul : (1 + c) * A₀ < ε ^ 2 - gap / 2 := by
    have : c * A₀ < gap / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    dsimp only [gap] at this ⊢
    linarith
  have hKfin : volume K < ⊤ := hKc.measure_lt_top
  let Ntot : ℝ := ((A.n : ℝ) + 1) * (((chartMultiIndices k).card : ℝ) + 1)
  let Kvol : ℝ := (volume K).toReal + 1
  let Emax : ℝ := Real.exp (2 * |δ| * (|M| + 1))
  have hNtot_pos : 0 < Ntot := by positivity
  have hKvol_pos : 0 < Kvol := by positivity
  have hEmax_pos : 0 < Emax := Real.exp_pos _
  let η_val : ℝ := Real.sqrt (gap / (4 * (1 + c⁻¹) * Ntot * Emax * Kvol))
  have hη_val_pos : 0 < η_val := Real.sqrt_pos.2 (by positivity)
  have hKO : K ⊆ O := by
    rintro y ⟨⟨a0, s0⟩, ⟨_, hs0⟩, rfl⟩
    change N - r < s0
    linarith [hs0.1]
  have hderiv_small : ∀ (i : Fin A.n), ∀ ab ∈ chartMultiIndices k, ∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ K,
      |chartWordDeriv (chartDirectionWord ab)
        (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) y| ≤ η_val := by
    intro i ab _
    have hcont_w := (contDiffOn_chartWordDeriv_param hIo hOo (hdiff_sm i)
      (chartDirectionWord ab)).continuousOn
    let g : ℝ × PlaneCoord → ℝ := fun z =>
      chartWordDeriv (chartDirectionWord ab)
        (fun y => (W z.1).logAt b A y i - (W τ₀).logAt b A y i) z.2
    have hg0 : ∀ y ∈ K, g (τ₀, y) = 0 := fun y _ => by
      have hzero : (fun y => (W τ₀).logAt b A y i - (W τ₀).logAt b A y i) = (0 : PlaneCoord → ℝ) := by
        funext y; simp
      change chartWordDeriv (chartDirectionWord ab)
        (fun y => (W τ₀).logAt b A y i - (W τ₀).logAt b A y i) y = 0
      rw [hzero]
      exact chartWordDeriv_zero_fun _ y
    have hopen_small : IsOpen {z : ℝ × PlaneCoord | z ∈ I ×ˢ O ∧ |g z| < η_val} :=
      (continuous_abs.comp_continuousOn hcont_w).isOpen_inter_preimage (hIo.prod hOo) (isOpen_Iio (a := η_val))
    have hsub_small : ({τ₀} : Set ℝ) ×ˢ K ⊆ {z | z ∈ I ×ˢ O ∧ |g z| < η_val} := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      dsimp only at hτ hy
      rw [mem_singleton_iff.1 hτ]
      exact ⟨⟨hτ₀I (mem_singleton τ₀), hKO hy⟩, by rw [hg0 y hy, abs_zero]; exact hη_val_pos⟩
    obtain ⟨J, _, hJo, _, hτ₀J, hKJ, hJsub⟩ :=
      generalized_tube_lemma isCompact_singleton hKc hopen_small hsub_small
    filter_upwards [hJo.mem_nhds (hτ₀J (mem_singleton τ₀))] with τ hτ y hy
    exact (hJsub (Set.mk_mem_prod hτ (hKJ hy))).2.le
  have hderiv_all : ∀ᶠ τ in 𝓝 τ₀, ∀ (i : Fin A.n), ∀ ab ∈ chartMultiIndices k, ∀ y ∈ K,
      |chartWordDeriv (chartDirectionWord ab)
        (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) y| ≤ η_val := by
    have h1 : ∀ i : Fin A.n, ∀ᶠ τ in 𝓝 τ₀, ∀ ab ∈ chartMultiIndices k, ∀ y ∈ K,
        |chartWordDeriv (chartDirectionWord ab)
          (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) y| ≤ η_val :=
      fun i => (Finset.eventually_all (chartMultiIndices k)).2 (hderiv_small i)
    exact ((Finset.eventually_all Finset.univ).2 (fun i _ => h1 i)).mono (fun τ h i => h i (Finset.mem_univ i))
  filter_upwards [hI_nhds, hderiv_all] with τ hτI hτderiv
  refine ⟨fun y hy => hIO τ hτI y (by change N - r < y 1; linarith), ?_⟩
  let Hτ : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab =>
    chartWordDeriv (chartDirectionWord ab) (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i)
  have hOstrip : endStrip N ⊆ O := fun y hy => by change N - r < y 1; linarith [show N < y 1 from hy]
  have hstrip_open : IsOpen (endStrip N) := isOpen_lt continuous_const (continuous_coord 1)
  have hHτ_per : ∀ (i : Fin A.n) (w : List PlaneCoord) (y : PlaneCoord),
      chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) (y + planeDir 0) =
      chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) y := by
    intro i w
    induction w with
    | nil =>
      intro y
      simp [chartWordDeriv, FloerCylinderMap.logAt, FloerCylinderMap.outward, planeDir,
        EuclideanSpace.single_apply, AddCircle.coe_add_period]
    | cons v w ih =>
      intro y
      change fderiv ℝ (chartWordDeriv w _) (y + planeDir 0) v = fderiv ℝ (chartWordDeriv w _) y v
      have heq : (fun z => chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i)
          (z + planeDir 0)) =
          chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) := funext ih
      have hcomp : fderiv ℝ (fun z => chartWordDeriv w
            (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) (z + planeDir 0)) y =
          fderiv ℝ (chartWordDeriv w
            (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i)) (y + planeDir 0) :=
        fderiv_comp_add_right (planeDir 0)
      rw [heq] at hcomp
      exact congrArg (fun L => L v) hcomp.symm
  have hHτ_zero : ∀ (i : Fin A.n) (w : List PlaneCoord) (y : PlaneCoord), S₀ + 1 < y 1 →
      chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) y = 0 := by
    intro i w
    induction w with
    | nil =>
      intro y hy
      change (W τ).logAt b A y i - (W τ₀).logAt b A y i = 0
      simp only [FloerCylinderMap.logAt, hWconst_b τ y hy.le, hWconst_b τ₀ y hy.le, sub_self]
    | cons v w ih =>
      intro y hy
      change fderiv ℝ (chartWordDeriv w _) y v = 0
      have hev : chartWordDeriv w (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_coord 1)).mem_nhds hy] with z hz
        exact ih z hz
      rw [hev.fderiv_eq]
      change fderiv ℝ (fun _ => (0 : ℝ)) y v = 0
      simp
  refine ⟨fun i ab y => G₀ i ab y + Hτ i ab y, ?_, ?_⟩
  · intro i ab hab
    have hfτ_sm : ContDiffOn ℝ ∞ (fun y => (W τ).logAt b A y i - (W τ₀).logAt b A y i) (endStrip N) :=
      ((hdiff_sm i).comp (contDiff_const.prod contDiff_id).contDiffOn
        (fun y hy => ⟨hτI, hy⟩)).mono hOstrip
    obtain ⟨hsm, hwk⟩ := smoothWordWeakOn hstrip_open hfτ_sm (chartDirectionWord ab)
    have hsum_eq : (fun y => (W τ).logAt b A y i - a.logAt b A y i) =
        fun y => ((W τ₀).logAt b A y i - a.logAt b A y i) +
          ((W τ).logAt b A y i - (W τ₀).logAt b A y i) := by funext y; ring
    refine ⟨?_, fun y => by dsimp only [Hτ]; rw [(hG₀ i ab hab).2.1 y, hHτ_per i _ y],
      (hG₀ i ab hab).2.2.add (hsm.continuousOn.aestronglyMeasurable hstrip_open.measurableSet)⟩
    rw [hsum_eq]
    exact chartWeakDerivWord_add hstrip_open _ (hG₀ i ab hab).1 hwk
  · have hH_sum : (∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal ((A.n : ℝ) * ((chartMultiIndices k).card : ℝ) * η_val ^ 2 * Emax * (volume K).toReal) := by
      have hterm : ∀ (i : Fin A.n), ∀ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ENNReal.ofReal (η_val ^ 2 * Emax) * volume K := by
        intro i ab hab
        have hsub : ∫⁻ y in endPeriod N, ENNReal.ofReal ((Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ∫⁻ y in K, ENNReal.ofReal (η_val ^ 2 * Emax) := by
          have hmeasP : MeasurableSet (endPeriod N) :=
            ((isClosed_le continuous_const (continuous_coord 0)).measurableSet).inter
              (((isOpen_lt (continuous_coord 0) continuous_const).measurableSet).inter
                (isClosed_le continuous_const (continuous_coord 1)).measurableSet)
          rw [← lintegral_indicator hmeasP, ← lintegral_indicator hKc.measurableSet]
          refine lintegral_mono fun y => ?_
          by_cases hyP : y ∈ endPeriod N
          · rw [indicator_of_mem hyP]
            by_cases hybig : S₀ + 1 < y 1
            · dsimp only [Hτ]; rw [hHτ_zero i _ y hybig]; simp
            · have hyK : y ∈ K := by
                refine ⟨(y 0, y 1), ⟨⟨hyP.1, hyP.2.1.le⟩, ⟨hyP.2.2, le_trans (not_lt.1 hybig) (le_max_right _ _)⟩⟩, pt_eta y⟩
              rw [indicator_of_mem hyK]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_pos _).le (sq_nonneg _))
              · exact sq_le_sq.2 (by rw [abs_of_pos hη_val_pos]; exact hτderiv i ab hab y hyK)
              · refine Real.exp_le_exp.2 ?_
                have hy1M : y 1 ≤ M := le_trans (not_lt.1 hybig) (le_max_right _ _)
                have h1 : 2 * δ * y 1 ≤ 2 * |δ| * |y 1| := by
                  calc 2 * δ * y 1 ≤ |2 * δ * y 1| := le_abs_self _
                    _ = 2 * |δ| * |y 1| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have h2 : |y 1| ≤ |M| + 1 := by
                  have hy0 : 0 ≤ y 1 := hN.trans hyP.2.2
                  rw [abs_of_nonneg hy0]
                  exact hy1M.trans ((le_abs_self M).trans (by linarith))
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          · rw [indicator_of_not_mem hyP]; exact zero_le _
        exact hsub.trans_eq (setLIntegral_const _ _)
      calc ∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
            ENNReal.ofReal ((Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∑ _i : Fin A.n, ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (η_val ^ 2 * Emax) * volume K :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hterm i ab hab
        _ = (A.n : ℝ≥0∞) * ((chartMultiIndices k).card : ℝ≥0∞) *
              (ENNReal.ofReal (η_val ^ 2 * Emax) * volume K) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ = ENNReal.ofReal ((A.n : ℝ) * ((chartMultiIndices k).card : ℝ) * η_val ^ 2 * Emax * (volume K).toReal) := by
            have hKeq : volume K = ENNReal.ofReal (volume K).toReal := (ENNReal.ofReal_toReal hKfin.ne).symm
            rw [hKeq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg η_val) hEmax_pos.le),
              ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            congr 1; ring
    have hsum_le : (∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G₀ i ab y + Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (1 + c) * I0 +
        ENNReal.ofReal (1 + c⁻¹) *
          (∑ i : Fin A.n, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
            ENNReal.ofReal ((Hτ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
      dsimp only [I0]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hG0m : AEMeasurable (fun y => ENNReal.ofReal (1 + c) *
          ENNReal.ofReal ((G₀ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (volume.restrict (endPeriod N)) := by
        have hgm : AEStronglyMeasurable (G₀ i ab) (volume.restrict (endPeriod N)) := by
          have hae_sub : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
            refine Measure.restrict_mono_ae ?_
            have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
              have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
                  (fun y : PlaneCoord => y + pt 0 (-N)) ⁻¹'
                    (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
                ext y; simp [pt, add_neg_eq_zero]
              rw [htr, measure_preimage_add_right]
              refine Measure.addHaar_submodule volume _ ?_
              intro htop
              have hmem : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
                rw [htop]; trivial
              simp [planeDir] at hmem
            filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyP
            exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)
          exact (hG₀ i ab hab).2.2.mono_measure hae_sub
        have hexpm : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))
        exact (((hgm.pow 2).mul hexpm.aestronglyMeasurable).aemeasurable.ennreal_ofReal).const_mul _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' hG0m]
      refine lintegral_mono fun y => ?_
      have hc1 : (0 : ℝ) ≤ 1 + c := by linarith
      have hc2 : (0 : ℝ) ≤ 1 + c⁻¹ := add_nonneg zero_le_one (inv_nonneg.2 hc_pos.le)
      have hexp_pos : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
        ← ENNReal.ofReal_add (mul_nonneg hc1 (mul_nonneg (sq_nonneg _) hexp_pos))
          (mul_nonneg hc2 (mul_nonneg (sq_nonneg _) hexp_pos))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := sq_add_le_young hc_pos (G₀ i ab y) (Hτ i ab y)
      nlinarith
    refine lt_of_le_of_lt (hsum_le.trans (add_le_add_left (mul_le_mul_left' hH_sum _) _)) ?_
    have hI0eq : I0 = ENNReal.ofReal A₀ := (ENNReal.ofReal_toReal hI0fin).symm
    have hc1 : (0 : ℝ) ≤ 1 + c := by linarith
    have hc2 : (0 : ℝ) ≤ 1 + c⁻¹ := add_nonneg zero_le_one (inv_nonneg.2 hc_pos.le)
    have hRHS_nn : 0 ≤ (A.n : ℝ) * ((chartMultiIndices k).card : ℝ) * η_val ^ 2 * Emax * (volume K).toReal :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hEmax_pos.le) ENNReal.toReal_nonneg
    rw [hI0eq, ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_add (mul_nonneg hc1 hA₀_nn) (mul_nonneg hc2 hRHS_nn)]
    refine (ENNReal.ofReal_lt_ofReal_iff hε2_pos).2 ?_
    have hηsq : η_val ^ 2 = gap / (4 * (1 + c⁻¹) * Ntot * Emax * Kvol) :=
      Real.sq_sqrt (by positivity)
    have h2nd : (1 + c⁻¹) * ((A.n : ℝ) * ((chartMultiIndices k).card : ℝ) * η_val ^ 2 * Emax * (volume K).toReal) ≤ gap / 4 := by
      rw [hηsq]
      have hAn : (A.n : ℝ) * ((chartMultiIndices k).card : ℝ) ≤ Ntot := by
        dsimp only [Ntot]; nlinarith
      have hKv : (volume K).toReal ≤ Kvol := by dsimp only [Kvol]; linarith
      have hpos1 : 0 < 1 + c⁻¹ := by positivity
      have h1 : (1 + c⁻¹) * ((A.n : ℝ) * ((chartMultiIndices k).card : ℝ) *
          (gap / (4 * (1 + c⁻¹) * Ntot * Emax * Kvol)) * Emax * (volume K).toReal) ≤
          (1 + c⁻¹) * (Ntot *
          (gap / (4 * (1 + c⁻¹) * Ntot * Emax * Kvol)) * Emax * Kvol) := by
        gcongr
      refine h1.trans_eq ?_
      field_simp [hpos1.ne', hNtot_pos.ne', hEmax_pos.ne', hKvol_pos.ne']
      ring
    linarith

theorem continuous_stage_of_smooth_maps
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (P : FloerCylinderPath T p q) (hsmall : P.admissible k δ)
    (hleft : ∀ s : ℝ, s ≤ -(R : ℝ) → P.H s = q.H ∧ P.J s = P.minus)
    (hright : ∀ s : ℝ, (R : ℝ) ≤ s → P.H s = p.H ∧ P.J s = P.plus)
    (W : ℝ → FloerCylinderMap T p q) (hWw : ∀ τ, (W τ).weighted k δ)
    (S₀ : ℝ) (hS₀ : 1 ≤ S₀)
    (hWsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞
      (fun z : ℝ × PlaneCoord => (W z.1).outward true z.2))
    (hWconst : ∀ τ y, S₀ + 1 ≤ |y 1| →
      (W τ).outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    @Continuous _ _ inferInstance (FloerStage.standard T p q k δ R)
      (fun τ : ℝ => FloerStage.mk P hsmall (W τ) (hWw τ) hleft hright) := by
  classical
  let γ : ℝ → FloerStage T p q k δ R := fun τ => FloerStage.mk P hsmall (W τ) (hWw τ) hleft hright
  change @Continuous _ _ inferInstance (FloerStage.standard T p q k δ R) γ
  unfold FloerStage.standard FloerStage.topology
  rw [continuous_induced_rng, continuous_generateFrom_iff]
  rintro S hS
  cases hS with
  | h a x j K hc hv ε hε =>
    by_cases hP : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (P.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
    · convert isOpen_univ; ext τ; simp only [mem_preimage, mem_setOf_eq, mem_univ, iff_true]; exact hP
    · convert isOpen_empty; ext τ; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]; exact hP
  | j a x v j K hc hv ε hε =>
    by_cases hP : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (P.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
    · convert isOpen_univ; ext τ; simp only [mem_preimage, mem_setOf_eq, mem_univ, iff_true]; exact hP
    · convert isOpen_empty; ext τ; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]; exact hP
  | core a ha x V ho hc hpatch n e ε hε =>
    exact isOpen_core_preimage W hWsm a x V ho hc n e ε hε
  | tail a ha b A hA N hN hEnd ε hε =>
    exact isOpen_tail_preimage W S₀ hS₀ hWsm hWconst a b A N hN ε hε

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
