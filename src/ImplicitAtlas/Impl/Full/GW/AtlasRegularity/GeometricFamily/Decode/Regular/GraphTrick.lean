import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic
import ImplicitAtlas.Specs.Full.AN.NodalFamily

/-!
# Inhomogeneous Cauchy–Riemann bootstrap via the graph trick

Reduces `C¹ → C^∞` interior regularity for `∂_y u = A(u) ∂_x u + b(z, u)` with smooth `A`
(`A(y)² = -1`) and smooth `b` to the homogeneous `C1SolutionSmooth` theorem by passing to
the graph `z ↦ (z, u z)` in `ℂ × E`.  Also proves `ℂ`-linearity of the extended-chart
derivative on a `NormalizingSurface`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric Filter ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

section GraphTrick

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The almost complex structure on `ℂ × E` whose holomorphic graphs are solutions of
`∂_y u = A(u) ∂_x u + b(z, u)`. -/
def graphA (A : E → E →L[ℝ] E) (b : ℂ → E → E) (p : ℂ × E) :
    (ℂ × E) →L[ℝ] (ℂ × E) :=
  let mulI : (ℂ × E) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.fst ℝ ℂ E)
  let reCLM : (ℂ × E) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ E)
  let imCLM : (ℂ × E) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ E)
  let sndPart : (ℂ × E) →L[ℝ] E :=
    (A p.2).comp (ContinuousLinearMap.snd ℝ ℂ E) +
      reCLM.smulRight (b p.1 p.2) -
      imCLM.smulRight (A p.2 (b p.1 p.2))
  (ContinuousLinearMap.inl ℝ ℂ E).comp mulI +
    (ContinuousLinearMap.inr ℝ ℂ E).comp sndPart

@[simp] theorem graphA_apply (A : E → E →L[ℝ] E) (b : ℂ → E → E) (p q : ℂ × E) :
    graphA A b p q =
      (Complex.I * q.1, A p.2 q.2 + q.1.re • b p.1 p.2 - q.1.im • A p.2 (b p.1 p.2)) := by
  ext <;> simp [graphA]

theorem graphA_sq {A : E → E →L[ℝ] E} {b : ℂ → E → E} {V : Set E}
    (hsq : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    {p : ℂ × E} (hp : p.2 ∈ V) (q : ℂ × E) :
    graphA A b p (graphA A b p q) = -q := by
  simp only [graphA_apply]
  apply Prod.ext
  · simp [← mul_assoc]
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.mul_im, add_zero, zero_add, map_sub, map_add, map_smul, hsq p.2 hp,
      smul_neg, neg_smul, neg_neg, Prod.snd_neg]
    abel

theorem contDiffOn_graphA {A : E → E →L[ℝ] E} {b : ℂ → E → E} {U : Set ℂ} {V : Set E}
    (hA : ContDiffOn ℝ ∞ A V)
    (hb : ContDiffOn ℝ ∞ (fun p : ℂ × E => b p.1 p.2) (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (graphA A b) (U ×ˢ V) := by
  have hA' : ContDiffOn ℝ ∞ (fun p : ℂ × E => A p.2) (U ×ˢ V) :=
    hA.comp contDiffOn_snd (fun _ hp => hp.2)
  have hAb : ContDiffOn ℝ ∞ (fun p : ℂ × E => A p.2 (b p.1 p.2)) (U ×ˢ V) :=
    hA'.clm_apply hb
  let reCLM : (ℂ × E) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ E)
  let imCLM : (ℂ × E) →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ E)
  have hcomp : ContDiffOn ℝ ∞
      (fun p : ℂ × E => (A p.2).comp (ContinuousLinearMap.snd ℝ ℂ E)) (U ×ˢ V) :=
    (ContinuousLinearMap.compL ℝ (ℂ × E) E E |>.flip (ContinuousLinearMap.snd ℝ ℂ E)).contDiff.comp_contDiffOn hA'
  have hre : ContDiffOn ℝ ∞ (fun p : ℂ × E => reCLM.smulRight (b p.1 p.2)) (U ×ˢ V) :=
    (ContinuousLinearMap.smulRightL ℝ (ℂ × E) E reCLM).contDiff.comp_contDiffOn hb
  have him : ContDiffOn ℝ ∞ (fun p : ℂ × E => imCLM.smulRight (A p.2 (b p.1 p.2))) (U ×ˢ V) :=
    (ContinuousLinearMap.smulRightL ℝ (ℂ × E) E imCLM).contDiff.comp_contDiffOn hAb
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℂ × E =>
      (A p.2).comp (ContinuousLinearMap.snd ℝ ℂ E) +
        reCLM.smulRight (b p.1 p.2) -
        imCLM.smulRight (A p.2 (b p.1 p.2))) (U ×ˢ V) :=
    (hcomp.add hre).sub him
  have hinr : ContDiffOn ℝ ∞ (fun p : ℂ × E =>
      (ContinuousLinearMap.inr ℝ ℂ E).comp
        ((A p.2).comp (ContinuousLinearMap.snd ℝ ℂ E) +
          reCLM.smulRight (b p.1 p.2) -
          imCLM.smulRight (A p.2 (b p.1 p.2)))) (U ×ˢ V) :=
    (ContinuousLinearMap.compL ℝ (ℂ × E) E (ℂ × E) (ContinuousLinearMap.inr ℝ ℂ E)).contDiff.comp_contDiffOn hsnd
  exact contDiffOn_const.add hinr

/-- Local `C¹ → C^∞` bootstrap for the inhomogeneous nonlinear Cauchy–Riemann equation
`∂_y u = A(u) ∂_x u + b(z, u)` on an open set `U ⊆ ℂ`. -/
theorem contDiffOn_of_inhomog_CR [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E} {b : ℂ → E → E} {U : Set ℂ} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hA : ContDiffOn ℝ ∞ A V)
    (hsq : ∀ y ∈ V, ∀ w : E, A y (A y w) = -w)
    (hb : ContDiffOn ℝ ∞ (fun p : ℂ × E => b p.1 p.2) (U ×ˢ V))
    {u : ℂ → E} (hmap : MapsTo u U V) (hu1 : ContDiffOn ℝ 1 u U)
    (heq : ∀ z ∈ U, fderiv ℝ u z Complex.I = A (u z) (fderiv ℝ u z 1) + b z (u z)) :
    ContDiffOn ℝ ∞ u U := by
  intro z₀ hz₀
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let φ : ℂ → ℂ := fun w => z₀ + s • w
  have hφ_maps : MapsTo φ (ball 0 1) U := by
    intro w hw
    apply hball
    rw [mem_ball, dist_eq_norm, show φ w - z₀ = s • w by simp [φ],
      norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_ball_zero_iff] at hw
    exact mul_lt_of_lt_one_right hs hw
  let b' : ℂ → E → E := fun w y => s • b (φ w) y
  let v : ℂ → ℂ × E := fun w => (w, u (φ w))
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hb' : ContDiffOn ℝ ∞ (fun p : ℂ × E => b' p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V) := by
    have hcomp : ContDiffOn ℝ ∞ (fun p : ℂ × E => b (φ p.1) p.2) (ball (0 : ℂ) 1 ×ˢ V) :=
      hb.comp ((hφ_sm.comp contDiff_fst).prod contDiff_snd).contDiffOn
        (fun p hp => ⟨hφ_maps hp.1, hp.2⟩)
    exact contDiffOn_const.smul hcomp
  have hv_maps : MapsTo v (ball 0 1) (ball (0 : ℂ) 1 ×ˢ V) :=
    fun w hw => ⟨hw, hmap (hφ_maps hw)⟩
  have hv1 : ContDiffOn ℝ 1 v (ball 0 1) :=
    contDiffOn_id.prod (hu1.comp (hφ_sm.of_le (by simp)).contDiffOn hφ_maps)
  have hv_eq : ∀ w ∈ ball (0 : ℂ) 1,
      fderiv ℝ v w Complex.I = graphA A b' (v w) (fderiv ℝ v w 1) := by
    intro w hw
    have hdu : DifferentiableAt ℝ u (φ w) :=
      (hu1.contDiffAt (hU.mem_nhds (hφ_maps hw))).differentiableAt (by simp)
    have hdφ : HasFDerivAt φ (s • ContinuousLinearMap.id ℝ ℂ) w := by
      simpa [φ] using (hasFDerivAt_const z₀ w).add ((hasFDerivAt_id w).const_smul s)
    have hduφ : HasFDerivAt (fun x => u (φ x))
        ((fderiv ℝ u (φ w)).comp (s • ContinuousLinearMap.id ℝ ℂ)) w :=
      hdu.hasFDerivAt.comp w hdφ
    have hdv : HasFDerivAt v
        ((ContinuousLinearMap.id ℝ ℂ).prod
          ((fderiv ℝ u (φ w)).comp (s • ContinuousLinearMap.id ℝ ℂ))) w :=
      (hasFDerivAt_id w).prod hduφ
    rw [hdv.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      graphA_apply, v, mul_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, sub_zero]
    apply Prod.ext
    · rfl
    · simp only [map_smul, b', heq (φ w) (hφ_maps hw), smul_add]
  obtain ⟨r, hr, hvr⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic.proved
      (ℂ × E) (graphA A b') (ball (0 : ℂ) 1 ×ˢ V)
      (isOpen_ball.prod hV) (contDiffOn_graphA hA hb')
      (fun p hp => graphA_sq hsq hp.2) v hv_maps hv1 hv_eq
  have huφ_at : ContDiffAt ℝ ∞ (fun w => u (φ w)) 0 :=
    (contDiffOn_snd.comp hvr (mapsTo_univ _ _)).contDiffAt (ball_mem_nhds 0 hr)
  let ψ : ℂ → ℂ := fun z => s⁻¹ • (z - z₀)
  have hψ_sm : ContDiffAt ℝ ∞ ψ z₀ :=
    (contDiff_const.smul (contDiff_id.sub contDiff_const)).contDiffAt
  have hψ0 : ψ z₀ = 0 := by simp [ψ]
  have hcomp : ContDiffAt ℝ ∞ ((fun w => u (φ w)) ∘ ψ) z₀ :=
    (hψ0 ▸ huφ_at).comp z₀ hψ_sm
  have hcongr : ((fun w => u (φ w)) ∘ ψ) = u := by
    ext z
    dsimp [φ, ψ]
    congr 1
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]
  rw [hcongr] at hcomp
  exact hcomp.contDiffWithinAt

end GraphTrick

section NormalizingChart

/-- In any extended chart of a `NormalizingSurface`, the inverse chart is `ℂ`-holomorphic,
so its real manifold derivative intertwines multiplication by `I` with `S.j`. -/
theorem mfderiv_extChartAt_symm_I (S : AN.NormalizingSurface) (z₀ : S.carrier)
    {w : ℂ} (hw : w ∈ (extChartAt 𝓘(ℝ, ℂ) z₀).target) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z₀).symm w (Complex.I * v) =
      S.j ((extChartAt 𝓘(ℝ, ℂ) z₀).symm w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z₀).symm w v) := by
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  have hVo : IsOpen φ.target := isOpen_extChartAt_target z₀
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) z₀).contMDiffAt
      (hVo.mem_nhds hw)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w (Complex.I * v) =
    Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w v)
  rw [hmd.mfderiv]
  have htr : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w φ.symm =
      (chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w) := by
    ext x
    simp [writtenInExtChartAt, φ, extChartAt]
  rw [htr, extChartAt_self_apply]
  have hmem : w ∈ ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)).source := by
    refine ⟨?_, ?_⟩
    · simpa [φ, extChartAt] using hw
    · exact mem_chart_source ℂ (φ.symm w)
  have hcd : ContDiffOn ℂ ω ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w))
      ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)).source := by
    have h := ((contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible
      (chart_mem_atlas ℂ z₀) (chart_mem_atlas ℂ (φ.symm w))).1
    simpa [contDiffPregroupoid] using h
  have hdiffC : DifferentiableAt ℂ ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)) w :=
    (hcd.contDiffAt (((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)).open_source.mem_nhds hmem)).differentiableAt
      (by simp)
  have hfd : fderivWithin ℝ ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)) (range 𝓘(ℝ, ℂ)) w =
      (fderiv ℂ ((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w)) w).restrictScalars ℝ := by
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [modelWithCornersSelf_coe, id_eq] at hfd ⊢
  rw [show fderivWithin ℝ (↑((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w))) (range id) w =
      (fderiv ℂ (↑((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w))) w).restrictScalars ℝ by
        simpa [modelWithCornersSelf_coe] using hfd]
  change (fderiv ℂ (↑((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w))) w) (Complex.I • v) =
    Complex.I • (fderiv ℂ (↑((chartAt ℂ z₀).symm ≫ₕ chartAt ℂ (φ.symm w))) w) v
  exact map_smul _ _ _

end NormalizingChart

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
