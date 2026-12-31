import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Quantization of Concentrating Floer Activity (`exists_activity_quantum`)

Proves the combined Floer-energy + Morse-variation quantization theorem:
there exists a uniform positive quantum `h > 0` such that along any marked sequence
`S : FloerMarkedSeq D x` and at every point `q : DM.PointedClasses 0 (2 + S.r)`,
either `concentration S q = 0` or `ENNReal.ofReal h ≤ concentration S q`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal Pointwise
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.QuantizationCore

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.LocalStokes

private local instance instT2SpaceReal : T2Space ℝ :=
  ⟨fun {x y} hxy => by
    have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hxy))
    refine ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos, Metric.mem_ball_self hpos,
      Set.disjoint_left.2 fun z hzx hzy => ?_⟩
    have h1 := Metric.mem_ball.1 hzx
    have h2 := Metric.mem_ball.1 hzy
    have htri := dist_triangle x z y
    rw [dist_comm x z, Real.dist_eq x y] at htri
    linarith only [h1, h2, htri]⟩

private local instance instLocallyCompactSpaceReal : LocallyCompactSpace ℝ :=
  ⟨fun x s hs => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2), Icc_mem_nhds (by linarith only [hε]) (by linarith only [hε]),
      fun y hy => hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith only [hy.1, hε], by linarith only [hy.2, hε]⟩),
      isCompact_Icc⟩⟩

private local instance instIsLocallyFiniteMeasureVolumeReal : IsLocallyFiniteMeasure (volume : Measure ℝ) :=
  ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩⟩

private local instance instSigmaFiniteVolumeReal : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨{ set := fun n => Set.Icc (-(n : ℝ)) (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      spanning := Set.iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, by rw [abs_lt] at hn; exact ⟨by linarith only [hn.1], by linarith only [hn.2]⟩⟩ }⟩⟩

private local instance instSFiniteVolumeReal : SFinite (volume : Measure ℝ) :=
  inferInstance

private lemma ca_apply {α E₁ F₁ : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {f : α → E₁ →L[ℝ] F₁} {g : α → E₁} {a : α}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => f x (g x)) a :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f a, g a)).comp (hf.prod_mk_nhds hg)

/-- Operator norm bound for a real-linear map `L : ℂ →L[ℝ] E` in terms of `‖L 1‖` and `‖L I‖`. -/
lemma opNorm_complex_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) : ‖L‖ ≤ ‖L (1 : ℂ)‖ + ‖L Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun z => ?_
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hz]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  have h1 : ‖z.re • L (1 : ℂ)‖ ≤ ‖z‖ * ‖L (1 : ℂ)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by rw [Complex.norm_eq_abs]; exact Complex.abs_re_le_abs z) (norm_nonneg _)
  have h2 : ‖z.im • L Complex.I‖ ≤ ‖z‖ * ‖L Complex.I‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs z) (norm_nonneg _)
  calc ‖z.re • L (1 : ℂ) + z.im • L Complex.I‖
      ≤ ‖z.re • L (1 : ℂ)‖ + ‖z.im • L Complex.I‖ := norm_add_le _ _
    _ ≤ ‖z‖ * ‖L (1 : ℂ)‖ + ‖z‖ * ‖L Complex.I‖ := add_le_add h1 h2
    _ = (‖L (1 : ℂ)‖ + ‖L Complex.I‖) * ‖z‖ := by ring

section RescalingAndPolar

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Induce a compatible `MetricSpace X` from `D : GraphMetric (GraphSpace X n)` whose underlying
`TopologicalSpace` is definitionally equal to `[TopologicalSpace X]`. -/
def metricSpaceOfGraphMetric (D : GraphMetric (GraphSpace X n)) : MetricSpace X := by
  let ι : X → GraphSpace X n := fun x => (x, (0 : AN.AngleCircle), AN.FloerSimplex.vertex 0)
  have hι_inj : Function.Injective ι := fun _ _ h => congrArg Prod.fst h
  have hι_top :
      @UniformSpace.toTopologicalSpace X
        (MetricSpace.induced ι hι_inj D.metric).toPseudoMetricSpace.toUniformSpace =
      ‹TopologicalSpace X› := by
    change TopologicalSpace.induced ι
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›
    rw [D.compatible]
    have hcont_ι : Continuous ι :=
      continuous_id.prod_mk (continuous_const.prod_mk continuous_const)
    have hcont_fst : Continuous (Prod.fst : GraphSpace X n → X) := continuous_fst
    refine le_antisymm ?_ hcont_ι.le_induced
    have h1 : TopologicalSpace.induced ι
        (inferInstance : TopologicalSpace (GraphSpace X n)) ≤
        TopologicalSpace.induced ι (TopologicalSpace.induced (Prod.fst : GraphSpace X n → X) ‹TopologicalSpace X›) :=
      induced_mono hcont_fst.le_induced
    rw [induced_compose] at h1
    change TopologicalSpace.induced ι _ ≤ TopologicalSpace.induced id ‹TopologicalSpace X› at h1
    rwa [induced_id] at h1
  exact (MetricSpace.induced ι hι_inj D.metric).replaceTopology hι_top.symm

/-- Shifting and rescaling a rescaled Morse path preserves `IsRescaledMorsePath`. -/
lemma isRescaledMorsePath_shift_scale {r lam s₀ : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (hlam_nn : 0 ≤ lam) (hlam_r : lam * r ≤ 1) :
    IsRescaledMorsePath (lam * r) (fun s => ℓ (s₀ + lam * s)) := by
  refine ⟨mul_nonneg hlam_nn hℓ.1, hlam_r, ?_, ?_⟩
  · have haff : ContDiff ℝ ⊤ (fun s : ℝ => s₀ + lam * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact hℓ.2.2.1.comp haff
  · intro s j
    have h1 := hℓ.2.2.2 (s₀ + lam * s) j
    have h2 : HasDerivAt (fun s' : ℝ => s₀ + lam * s') lam s := by
      simpa using (hasDerivAt_const s s₀).add ((hasDerivAt_id s).const_mul lam)
    have h3 := h1.comp s h2
    convert h3 using 1
    ring

omit [FiniteDimensional ℝ E] in
/-- Derivative of `u ∘ (ζ ↦ w₀ + lam * ζ)` is `lam • mfderiv u (w₀ + lam * ζ)`. -/
lemma mfderiv_comp_affine [IsManifold 𝓘(ℝ, E) ∞ X] {u : ℂ → X} {U : Set ℂ} (hUo : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U) (w₀ : ℂ) (lam : ℝ)
    {ζ : ℂ} (hζ : w₀ + (lam : ℂ) * ζ ∈ U) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : ℂ => u (w₀ + (lam : ℂ) * z)) ζ v =
      lam • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (w₀ + (lam : ℂ) * ζ) v := by
  let φ : ℂ → ℂ := fun z => w₀ + (lam : ℂ) * z
  have hφ_fd : HasFDerivAt φ ((lam : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul lam
    have h2 := (hasFDerivAt_const (𝕜 := ℝ) w₀ ζ).add h1
    convert h2 using 1
    ext z; simp [φ, Complex.real_smul]
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ζ :=
    mdifferentiableAt_iff_differentiableAt.2 hφ_fd.differentiableAt
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ ζ) :=
    (hu.contMDiffAt (hUo.mem_nhds hζ)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp ζ hu_md hφ_md
  have h1 := DFunLike.congr_fun hcomp v
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z : ℂ => u (w₀ + (lam : ℂ) * z)) ζ v =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ ζ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ ζ v) at h1
  rw [h1, mfderiv_eq_fderiv, hφ_fd.fderiv]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ ζ) (lam • v) = _
  rw [_root_.map_smul]

omit [FiniteDimensional ℝ E] in
/-- Shifting by `w₀ = s₀ + i t₁` and scaling by `lam > 0` transforms `IsRescaledFloerOn` cleanly. -/
lemma isRescaledFloerOn_shift_scale {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r lam s₀ t₁ : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hUo : IsOpen U) (hu : IsRescaledFloerOn σ ℓ t₀ r u U) :
    let w₀ : ℂ := (s₀ : ℂ) + (t₁ : ℂ) * Complex.I
    let φ : ℂ → ℂ := fun ζ => w₀ + (lam : ℂ) * ζ
    IsRescaledFloerOn σ (fun s => ℓ (s₀ + lam * s)) (t₀ + r * t₁) (lam * r) (u ∘ φ) (φ ⁻¹' U) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro w₀ φ
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨hu.1.comp hφ_cd.contMDiff.contMDiffOn (Set.mapsTo_preimage _ _), fun ζ hζ => ?_⟩
  have hre : (φ ζ).re = s₀ + lam * ζ.re := by simp [φ, w₀]
  have him : (φ ζ).im = t₁ + lam * ζ.im := by simp [φ, w₀]
  have htime : (t₀ + r * t₁ + lam * r * ζ.im) / (2 * Real.pi) =
      (t₀ + r * (φ ζ).im) / (2 * Real.pi) := by rw [him]; ring
  have hd1 := mfderiv_comp_affine hUo hu.1 w₀ lam hζ (1 : ℂ)
  have hdI := mfderiv_comp_affine hUo hu.1 w₀ lam hζ Complex.I
  change (σ.almostComplex (ℓ (s₀ + lam * ζ.re))).endo (u (φ ζ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ (1 : ℂ)) +
      (lam * r / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (ℓ (s₀ + lam * ζ.re)) y
          (((t₀ + r * t₁ + lam * r * ζ.im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (u (φ ζ)) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ Complex.I
  rw [hd1, hdI, ← hre, htime]
  have heq := congrArg (fun v => lam • v) (hu.2 (φ ζ) hζ)
  simp only [smul_add, smul_smul, _root_.map_smul] at heq ⊢
  convert heq using 2
  ring

omit [FiniteDimensional ℝ E] in
/-- Pointwise rescaling identity for `rescaledFloerDensity` under `ζ ↦ w₀ + lam * ζ`. -/
lemma rescaledFloerDensity_shift_scale {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r lam s₀ t₁ : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hUo : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U)
    {ζ : ℂ} (hζ : (s₀ : ℂ) + (t₁ : ℂ) * Complex.I + (lam : ℂ) * ζ ∈ U) :
    let w₀ : ℂ := (s₀ : ℂ) + (t₁ : ℂ) * Complex.I
    let φ : ℂ → ℂ := fun z => w₀ + (lam : ℂ) * z
    rescaledFloerDensity σ (fun s => ℓ (s₀ + lam * s)) (t₀ + r * t₁) (lam * r) (u ∘ φ) ζ =
      lam ^ 2 * rescaledFloerDensity σ ℓ t₀ r u (φ ζ) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro w₀ φ
  have hre : (φ ζ).re = s₀ + lam * ζ.re := by simp [φ, w₀]
  have him : (φ ζ).im = t₁ + lam * ζ.im := by simp [φ, w₀]
  have htime : (t₀ + r * t₁ + lam * r * ζ.im) / (2 * Real.pi) =
      (t₀ + r * (φ ζ).im) / (2 * Real.pi) := by rw [him]; ring
  have hd1 := mfderiv_comp_affine hUo hu w₀ lam hζ (1 : ℂ)
  have hdI := mfderiv_comp_affine hUo hu w₀ lam hζ Complex.I
  unfold rescaledFloerDensity
  dsimp only [Function.comp_apply]
  change (M.symp.omega (u (φ ζ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ (1 : ℂ))
      ((σ.almostComplex (ℓ (s₀ + lam * ζ.re))).endo (u (φ ζ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ (1 : ℂ))) +
    M.symp.omega (u (φ ζ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ Complex.I -
        (lam * r / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (ℓ (s₀ + lam * ζ.re)) y
            (((t₀ + r * t₁ + lam * r * ζ.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) (u (φ ζ)))
      ((σ.almostComplex (ℓ (s₀ + lam * ζ.re))).endo (u (φ ζ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (w₀ + (lam : ℂ) * z)) ζ Complex.I -
          (lam * r / (2 * Real.pi)) • AN.hamiltonianField M.symp
            (fun y => σ.hamiltonian (ℓ (s₀ + lam * ζ.re)) y
              (((t₀ + r * t₁ + lam * r * ζ.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) (u (φ ζ))))) / 2 = _
  rw [hd1, hdI, ← hre, htime]
  have hvt : lam • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ ζ) Complex.I -
      (lam * r / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (ℓ (φ ζ).re) y (((t₀ + r * (φ ζ).im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (u (φ ζ)) =
      lam • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (φ ζ) Complex.I -
        (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (ℓ (φ ζ).re) y (((t₀ + r * (φ ζ).im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (u (φ ζ))) := by
    rw [smul_sub, smul_smul]; congr 2; ring
  rw [hvt]
  simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  dsimp only [φ]
  ring

omit [FiniteDimensional ℝ E] in
/-- Scale invariance of `rescaledFloerEnergy` under `φ ζ = w₀ + lam * ζ` (`lam > 0`). -/
lemma rescaledFloerEnergy_shift_scale {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r lam s₀ t₁ : ℝ} (hlam : 0 < lam)
    {u : ℂ → X} {U : Set ℂ} (hUo : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U)
    {V : Set ℂ} (hVm : MeasurableSet V)
    (hVU : ∀ ζ ∈ V, (s₀ : ℂ) + (t₁ : ℂ) * Complex.I + (lam : ℂ) * ζ ∈ U) :
    let w₀ : ℂ := (s₀ : ℂ) + (t₁ : ℂ) * Complex.I
    let φ : ℂ → ℂ := fun z => w₀ + (lam : ℂ) * z
    rescaledFloerEnergy σ (fun s => ℓ (s₀ + lam * s)) (t₀ + r * t₁) (lam * r) (u ∘ φ) V =
      rescaledFloerEnergy σ ℓ t₀ r u (φ '' V) := by
  intro w₀ φ
  unfold rescaledFloerEnergy
  have hcongr : ∫⁻ ζ in V, ENNReal.ofReal
      (rescaledFloerDensity σ (fun s => ℓ (s₀ + lam * s)) (t₀ + r * t₁) (lam * r) (u ∘ φ) ζ) =
      ENNReal.ofReal (lam ^ 2) * ∫⁻ ζ in V, ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u (φ ζ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hVm (Eventually.of_forall fun ζ hζ => ?_)
    rw [rescaledFloerDensity_shift_scale hUo hu (hVU ζ hζ), ENNReal.ofReal_mul (sq_nonneg lam)]
  rw [hcongr]
  -- Pushforward of `volume` under `φ ζ = w₀ + lam • ζ` is `(ENNReal.ofReal (lam ^ 2))⁻¹ • volume`!
  have hφ_eq : φ = fun ζ : ℂ => w₀ + lam • ζ := funext fun ζ => by simp [φ, Complex.real_smul]
  let hφ_homeo : Homeomorph ℂ ℂ :=
    (Homeomorph.smulOfNeZero (G₀ := ℝ) lam hlam.ne').trans (Homeomorph.addLeft w₀)
  have hφ_coe : (hφ_homeo : ℂ → ℂ) = φ := funext fun ζ => by simp [hφ_homeo, φ, Complex.real_smul]
  have hme : MeasurableEmbedding φ := hφ_coe ▸ hφ_homeo.measurableEmbedding
  have hmap : Measure.map φ (volume : Measure ℂ) = (ENNReal.ofReal (lam ^ 2))⁻¹ • (volume : Measure ℂ) := by
    ext s hs
    rw [Measure.map_apply hme.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : φ ⁻¹' s = lam⁻¹ • ((w₀ + ·) ⁻¹' s) := by
      ext ζ
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hlam.ne'),
        inv_inv, Set.mem_preimage, hφ_eq]
    rw [hpre, Measure.addHaar_smul, Complex.finrank_real_complex,
      abs_of_nonneg (sq_nonneg _), inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hlam),
      measure_preimage_add]
  have hmp : MeasurePreserving φ (volume : Measure ℂ) ((ENNReal.ofReal (lam ^ 2))⁻¹ • (volume : Measure ℂ)) :=
    ⟨hme.measurable, hmap⟩
  rw [hmp.setLIntegral_comp_emb hme (fun w => ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w)) V,
    Measure.restrict_smul, lintegral_smul_measure, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (sq_pos_of_pos hlam)).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Polar-coordinate Lebesgue integral identity on a round annulus `{R₁ < ‖z‖ < R₂}` for any
nonnegative function `g` continuous on the closed annulus `{R₁ ≤ ‖z‖ ≤ R₂}`. -/
lemma polar_lintegral_annulus_eq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {g : ℂ → ℝ} (hg_cont : ContinuousOn g {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂})
    (hg_nn : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → 0 ≤ g z) :
    ∫⁻ w in {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}, ENNReal.ofReal (g w) =
      ENNReal.ofReal (∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ρ * g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  let A : Set ℂ := {z : ℂ | R₁ < ‖z‖ ∧ ‖z‖ < R₂}
  let K : Set ℂ := {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAK : A ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hK_comp : IsCompact K := by
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset hK_cl fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hg_int : IntegrableOn g A volume :=
    (hg_cont.integrableOn_compact hK_comp).mono_set hAK
  have hnn_ae : ∀ᵐ z ∂(volume.restrict A), 0 ≤ g z :=
    (ae_restrict_iff' hAo.measurableSet).2 (Eventually.of_forall fun z hz => hg_nn z hz.1.le hz.2.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hnn_ae]
  congr 1
  -- Push from `ℂ` to `ℝ × ℝ` via `Complex.volume_preserving_equiv_real_prod`, then use `integral_comp_polarCoord_symm`!
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hme : MeasurableEmbedding e := e.measurableEmbedding
  have h1 : ∫ w in A, g w = ∫ x, (e '' A).indicator (fun y => g (e.symm y)) x := by
    rw [← integral_indicator hAo.measurableSet, ← hmp.integral_comp hme ((e '' A).indicator (fun y => g (e.symm y)))]
    congr 1; funext w
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show e w ∈ e '' A from ⟨w, hw, rfl⟩),
        Homeomorph.symm_apply_apply]
    · rw [Set.indicator_of_not_mem hw, Set.indicator_of_not_mem (by rintro ⟨w', hw', h⟩; exact hw (e.injective h ▸ hw'))]
  rw [h1, ← integral_comp_polarCoord_symm]
  have hind : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
      p.1 • (e '' A).indicator (fun x => g (e.symm x)) (polarCoord.symm p) =
      (Set.Ioo R₁ R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ => q.1 * g ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))) p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hpt : e.symm (polarCoord.symm p) = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [e, polarCoord, Complex.exp_ofReal_mul_I_re]
      · simp [e, polarCoord, Complex.exp_ofReal_mul_I_im]
    have hnorm_p : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmem : polarCoord.symm p ∈ e '' A ↔ p ∈ Set.Ioo R₁ R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      constructor
      · rintro ⟨w, hw, hwe⟩
        have hw_eq : w = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
          rw [← hpt, ← hwe, Homeomorph.symm_apply_apply]
        rw [hw_eq] at hw
        change R₁ < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ < R₂ at hw
        rw [hnorm_p] at hw
        exact ⟨hw, hp.2⟩
      · rintro ⟨hpR, _⟩
        refine ⟨(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I), ?_, ?_⟩
        · change R₁ < ‖_‖ ∧ ‖_‖ < R₂; rw [hnorm_p]; exact hpR
        · rw [← hpt, Homeomorph.apply_symm_apply]
    by_cases h : polarCoord.symm p ∈ e '' A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.1 h), hpt, smul_eq_mul]
    · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem (fun h' => h (hmem.2 h')), smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hind]
  have hsub_t : Set.Ioo R₁ R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := fun p hp =>
    ⟨hR₁.trans hp.1.1, hp.2⟩
  rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Set.inter_eq_right.2 hsub_t]
  -- Fubini on `Ioo R₁ R₂ ×ˢ Ioo (-π) π`, then `2π`-periodicity in `θ`!
  let F : ℝ × ℝ → ℝ := fun q => q.1 * g ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I))
  have hF_cont : ContinuousOn F (Set.Icc R₁ R₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine continuousOn_fst.mul (hg_cont.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
      fun q hq => ?_)
    have hnorm_q : ‖(q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)‖ = q.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR₁.le.trans hq.1.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hnorm_q]; exact hq.1.1, by rw [hnorm_q]; exact hq.1.2⟩
  have hF_int : IntegrableOn F (Set.Ioo R₁ R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hIoo_Ioc : ∀ (a b : ℝ), (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioc a b := fun a b => by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.diff_eq_empty.2 Set.Ioo_subset_Ioc_self]; simp,
      measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := b))⟩
    exact le_antisymm hx.1.2 (not_lt.1 fun h => hx.2 ⟨hx.1.1, h⟩)
  change ∫ z in Set.Ioo R₁ R₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, F z ∂(volume.prod volume) = _
  rw [MeasureTheory.setIntegral_prod F hF_int,
    MeasureTheory.setIntegral_congr_set (hIoo_Ioc R₁ R₂),
    ← intervalIntegral.integral_of_le hR₁₂.le]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [Set.uIcc_of_le hR₁₂.le] at hρ
  rw [MeasureTheory.setIntegral_congr_set (hIoo_Ioc (-Real.pi) Real.pi),
    ← intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hper : Function.Periodic (fun θ : ℝ => F (ρ, θ)) (2 * Real.pi) := fun θ => by
    dsimp only [F]
    have hce : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hce]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have heq_end : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [heq_end, zero_add] at hshift
  exact hshift

end RescalingAndPolar

section SmallAnnulusEnergy

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
  (chartD chartDi)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (contMDiffAt_chart_symm)

/-- Pointwise chart-derivative bound from `rescaledFloerDensity`: if `u` solves `IsRescaledFloerOn`
at `z` inside the tame/Hamiltonian chart ball `K_y`, then
`‖fderiv ℝ (fun w => chartAt E p (u w)) z‖ ≤ 2 * √(2 * rescaledFloerDensity / c_tame) + r * C_X / (2π)`. -/
lemma chart_fderiv_bound_of_rescaledDensity {σ : AN.FloerHamiltonianSimplex M.symp n}
    {g : Mesh.Good E X} {y : X} {c_tame C_X : ℝ} (hc_pos : 0 < c_tame)
    (htame : ∀ (p_s : AN.FloerSimplex n) (a : E),
      a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
      ∀ (w : E), c_tame * ‖w‖ ^ 2 ≤
        M.symp.omega ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)
          ((σ.almostComplex p_s).endo ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)))
    (hCX : ∀ (p_s : AN.FloerSimplex n) (a : E),
      a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
      ∀ (τ : AN.FloerTime),
        ‖chartD 𝓘(ℝ, E) (g.idx y) ((chartAt E (g.idx y)).symm a)
          (AN.hamiltonianField M.symp (fun z => σ.hamiltonian p_s z τ) ((chartAt E (g.idx y)).symm a))‖ ≤ C_X)
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} (hr_nn : 0 ≤ r)
    {u : ℂ → X} {U : Set ℂ} (hUo : IsOpen U) (hu : IsRescaledFloerOn σ ℓ t₀ r u U)
    {z : ℂ} (hz : z ∈ U) (hdist : dist (u z) y < g.ℓ)
    {B_dens : ℝ} (hdens : rescaledFloerDensity σ ℓ t₀ r u z ≤ B_dens) :
    ‖fderiv ℝ (fun w : ℂ => chartAt E (g.idx y) (u w)) z‖ ≤
      2 * Real.sqrt (B_dens / c_tame) + r * C_X / (2 * Real.pi) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  set p := g.idx y
  have hnear := g.near y (u z) hdist
  have ha_K : chartAt E p (u z) ∈ Metric.closedBall (chartAt E p p) (3 * g.r p / 4) := by
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hnear; linarith only [hnear.2, g.rpos p]
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z :=
    (hu.1.contMDiffAt (hUo.mem_nhds hz)).mdifferentiableAt (by simp)
  have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (u z) :=
    (contMDiffAt_extChartAt' (n := ∞) hnear.1).mdifferentiableAt (by simp)
  have hcomp : ∀ v : ℂ, fderiv ℝ (fun w : ℂ => chartAt E p (u w)) z v =
      chartD 𝓘(ℝ, E) p (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v) := fun v => by
    have h1 := DFunLike.congr_fun (mfderiv_comp z hch_md hu_md) v
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  set x := u z
  set J := (σ.almostComplex (ℓ z.re)).endo x
  set τ : AN.FloerTime := (((t₀ + r * z.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)
  set XH := AN.hamiltonianField M.symp (fun q => σ.hamiltonian (ℓ z.re) q τ) x
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)
  set vt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I - (r / (2 * Real.pi)) • XH
  have hdens_eq := (rescaledFloerDensity_eq_symp_add_ham hu hz).1
  have hvt_eq : vt = J vs := by
    have heq := hu.2 z hz
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I - (r / (2 * Real.pi)) • XH = J vs
    rw [← heq]; abel
  have hω_vs : M.symp.omega x vs (J vs) = rescaledFloerDensity σ ℓ t₀ r u z := by
    exact hdens_eq.symm
  have hω_vt : M.symp.omega x vt (J vt) = rescaledFloerDensity σ ℓ t₀ r u z := by
    rw [hvt_eq, (σ.almostComplex (ℓ z.re)).sq x vs, map_neg, M.symp.skew x (J vs) vs, neg_neg, hω_vs]
  have hbd_vec : ∀ v : TangentSpace 𝓘(ℝ, E) x, M.symp.omega x v (J v) ≤ B_dens →
      ‖chartD 𝓘(ℝ, E) p x v‖ ≤ Real.sqrt (B_dens / c_tame) := by
    intro v hv
    set w := chartD 𝓘(ℝ, E) p x v
    have hinv_pt : (chartAt E p).symm (chartAt E p x) = x := (chartAt E p).left_inv hnear.1
    have hdi : chartDi 𝓘(ℝ, E) p (chartAt E p x) w =
        cast (congrArg (TangentSpace 𝓘(ℝ, E)) hinv_pt.symm) v := by
      have h1 := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.chartEquiv
        𝓘(ℝ, E) p (by rw [extChartAt_source]; exact hnear.1)).symm_apply_apply v
      -- Wait: `chartDi p (chart p x) (chartD p x v)` equals `v` after `hinv_pt`!
      dsimp only [w, chartDi, chartD]
      have hsymm_cast : ∀ (y : X) (hy : y = x),
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) x v) =
          cast (congrArg (TangentSpace 𝓘(ℝ, E)) hy.symm) v := by
        rintro y rfl; exact h1
      exact hsymm_cast ((chartAt E p).symm (chartAt E p x)) hinv_pt
    have htm := htame (ℓ z.re) (chartAt E p x) ha_K w
    have htm' : c_tame * ‖w‖ ^ 2 ≤ M.symp.omega x v (J v) := by
      have hgen : ∀ (y : X) (hy : y = x) (u' : TangentSpace 𝓘(ℝ, E) y),
          u' = cast (congrArg (TangentSpace 𝓘(ℝ, E)) hy.symm) v →
          M.symp.omega y u' ((σ.almostComplex (ℓ z.re)).endo y u') = M.symp.omega x v (J v) := by
        rintro y rfl u' rfl; rfl
      rw [hgen _ hinv_pt _ hdi] at htm; exact htm
    have hsq : ‖w‖ ^ 2 ≤ B_dens / c_tame := by
      rw [le_div_iff₀ hc_pos]; linarith only [htm', hv]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg w)] at h1
  have h1_le : ‖fderiv ℝ (fun w : ℂ => chartAt E p (u w)) z (1 : ℂ)‖ ≤ Real.sqrt (B_dens / c_tame) := by
    rw [hcomp (1 : ℂ)]; exact hbd_vec vs (hω_vs.le.trans hdens)
  have hI_le : ‖fderiv ℝ (fun w : ℂ => chartAt E p (u w)) z Complex.I‖ ≤
      Real.sqrt (B_dens / c_tame) + r * C_X / (2 * Real.pi) := by
    rw [hcomp Complex.I]
    have hsplit : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I = vt + (r / (2 * Real.pi)) • XH := by
      simp only [vt]; abel
    rw [hsplit, map_add, _root_.map_smul]
    refine (norm_add_le _ _).trans (add_le_add (hbd_vec vt (hω_vt.le.trans hdens)) ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r / (2 * Real.pi))]
    have hX := hCX (ℓ z.re) (chartAt E p x) ha_K τ
    rw [(chartAt E p).left_inv hnear.1] at hX
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hr_nn) hpi.le
  refine (opNorm_complex_le (fderiv ℝ (fun w : ℂ => chartAt E p (u w)) z)).trans ?_
  linarith only [h1_le, hI_le]

set_option maxHeartbeats 800000 in
/-- Unified small-annulus energy decay for rescaled Floer solutions (covering BOTH bubble branches
`r = 0` and rescaled zero-winding main-branch annuli `r > 0`) with a **fixed** energy threshold
`δ_E > 0` independent of `ε`! -/
theorem small_annulus_rescaled_energy_le (σ : AN.FloerHamiltonianSimplex M.symp n)
    (hLF : FloerLocalFacts σ) :
    ∃ δ_E : ℝ, 0 < δ_E ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ r₀ T : ℝ, 0 < r₀ ∧ 0 < T ∧
          ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ),
            IsRescaledMorsePath r ℓ →
            ∀ (u : ℂ → X) (ρ₁ ρ₂ : ℝ),
              0 < ρ₁ → r * ρ₂ ≤ r₀ → Real.exp T * ρ₁ < Real.exp (-T) * ρ₂ →
              IsRescaledFloerOn σ ℓ t₀ r u {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} →
              rescaledFloerEnergy σ ℓ t₀ r u {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ≤ ENNReal.ofReal δ_E →
              rescaledFloerEnergy σ ℓ t₀ r u
                {z : ℂ | Real.exp T * ρ₁ < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * ρ₂} ≤ ENNReal.ofReal ε := by
  haveI : CompactSpace X := M.compact
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  obtain ⟨g, _⟩ := Mesh.exists_good E X 1 zero_lt_one
  obtain ⟨δ_bn, hδ_bn_pos, hbn⟩ := hLF.bubbleNeck
  obtain ⟨δ_mv, C_mv, hδ_mv_pos, hC_mv_pos, hmv⟩ := hLF.meanValue
  obtain ⟨C_am, hCam_nn, hamgm⟩ := exists_am_gm_bound σ
  let δ_E : ℝ := min δ_bn δ_mv
  have hδE_pos : 0 < δ_E := lt_min hδ_bn_pos hδ_mv_pos
  -- Build a finite net `S : Finset X` with convex chart balls and uniform constants `(c_t_min, C_X_max, B_ω_max)`.
  let r_net0 : ℝ := min (g.δ / 8) (g.δ₁ / 4)
  have hr_net0_pos : 0 < r_net0 := lt_min (by linarith only [g.δpos]) (by linarith only [g.δ₁pos])
  have hgood_ball : ∀ y : X, ∃ (r_y ρ_y' : ℝ), 0 < r_y ∧ r_y ≤ r_net0 ∧ 0 < ρ_y' ∧
      (∀ a ∈ Metric.ball (chartAt E (g.idx y) y) ρ_y',
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4)) ∧
      (∀ x : X, dist x y < 2 * r_y → chartAt E (g.idx y) x ∈ Metric.ball (chartAt E (g.idx y) y) ρ_y') := by
    intro y
    set p := g.idx y
    have hy_near := g.near y y (by rw [dist_self]; exact g.ℓpos)
    let ρ_y' : ℝ := g.r p / 4
    have hρy'_pos : 0 < ρ_y' := by dsimp only [ρ_y']; linarith only [g.rpos p]
    have hcont_ch : ContinuousAt (chartAt E p) y := (chartAt E p).continuousAt hy_near.1
    obtain ⟨r₁, hr₁, hr₁_map⟩ := Metric.continuousAt_iff.1 hcont_ch ρ_y' hρy'_pos
    let r_y : ℝ := min (r₁ / 2) r_net0
    have hry_pos : 0 < r_y := lt_min (half_pos hr₁) hr_net0_pos
    refine ⟨r_y, ρ_y', hry_pos, min_le_right _ _, hρy'_pos, fun a ha => ?_, fun x hx => ?_⟩
    · rw [Metric.mem_closedBall]
      have htri := dist_triangle a (chartAt E p y) (chartAt E p p)
      have ha' : dist a (chartAt E p y) < g.r p / 4 := Metric.mem_ball.1 ha
      have hny : dist (chartAt E p y) (chartAt E p p) < g.r p / 2 := Metric.mem_ball.1 hy_near.2
      linarith only [htri, ha', hny]
    · have hxr₁ : dist x y < r₁ := by
        have : r_y ≤ r₁ / 2 := min_le_left _ _
        linarith only [hx, this]
      exact Metric.mem_ball.2 (hr₁_map hxr₁)
  choose r_y ρ_y' hry_pos hry_le hρy'_pos hρy'_sub hry_map using hgood_ball
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun y : X => Metric.ball y (r_y y / 2))
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos (hry_pos x))⟩)
  have hS : ∀ x : X, ∃ y ∈ S, dist x y < r_y y / 2 := fun x => by
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.1 (hS_cov (Set.mem_univ x))
    exact ⟨y, hyS, Metric.mem_ball.1 hxy⟩
  obtain ⟨r_net, hr_net_pos, hr_net_le⟩ : ∃ r_net > 0, ∀ y ∈ S, r_net ≤ r_y y / 2 := by
    by_cases hSne : S.Nonempty
    · exact ⟨S.inf' hSne fun y => r_y y / 2, (Finset.lt_inf'_iff hSne).2 fun y _ => half_pos (hry_pos y),
        fun y hy => Finset.inf'_le (fun y => r_y y / 2) hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  have hchart_const : ∀ y : X, ∃ (c_t C_X B_ω : ℝ),
      0 < c_t ∧ 0 ≤ C_X ∧ 0 ≤ B_ω ∧
      (∀ (p_s : AN.FloerSimplex n) (a : E),
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
        ∀ (w : E), c_t * ‖w‖ ^ 2 ≤
          M.symp.omega ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w)
            ((σ.almostComplex p_s).endo ((chartAt E (g.idx y)).symm a) (chartDi 𝓘(ℝ, E) (g.idx y) a w))) ∧
      (∀ (p_s : AN.FloerSimplex n) (a : E),
        a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4) →
        ∀ (τ : AN.FloerTime),
          ‖chartD 𝓘(ℝ, E) (g.idx y) ((chartAt E (g.idx y)).symm a)
            (AN.hamiltonianField M.symp (fun z => σ.hamiltonian p_s z τ) ((chartAt E (g.idx y)).symm a))‖ ≤ C_X) ∧
      (∀ a ∈ Metric.closedBall (chartAt E (g.idx y) (g.idx y)) (3 * g.r (g.idx y) / 4),
        ‖Target.form M (g.idx y) a‖ ≤ B_ω) := by
    intro y
    set p := g.idx y
    let K_y : Set E := Metric.closedBall (chartAt E p p) (3 * g.r p / 4)
    have hKy_sub : K_y ⊆ (chartAt E p).target :=
      (Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)
    have hKy_comp : IsCompact K_y := isCompact_closedBall _ _
    obtain ⟨c_t, _, C_X, _, hc_pos, _, hCX_nn, _, htame, _, hCX⟩ :=
      chart_tame_and_ham_bounds σ p hKy_comp hKy_sub
    obtain ⟨B_ω0, hBω0⟩ := (hKy_comp.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((Target.form_smooth M p).continuousOn.mono hKy_sub))).bddAbove
    exact ⟨c_t, C_X, max B_ω0 0, hc_pos, hCX_nn, le_max_right _ _, htame, hCX,
      fun a ha => (hBω0 ⟨a, ha, rfl⟩).trans (le_max_left _ _)⟩
  choose c_t C_X B_ω hct_pos hCX_nn hBω_nn htame hCX hBω using hchart_const
  obtain ⟨c_t_min, hct_min_pos, hct_min⟩ : ∃ c > 0, ∀ y ∈ S, c ≤ c_t y := by
    by_cases hSne : S.Nonempty
    · exact ⟨S.inf' hSne c_t, (Finset.lt_inf'_iff hSne).2 fun y _ => hct_pos y, fun y hy => Finset.inf'_le c_t hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  let C_X_max : ℝ := ∑ y ∈ S, C_X y
  let B_ω_max : ℝ := ∑ y ∈ S, B_ω y
  have hCXm_nn : 0 ≤ C_X_max := Finset.sum_nonneg fun y _ => hCX_nn y
  have hBωm_nn : 0 ≤ B_ω_max := Finset.sum_nonneg fun y _ => hBω_nn y
  -- Uniform boundary constant `M_c` for `R * ‖fderiv (chart ∘ u) z‖` at `‖z‖ = R ≤ 1`, `r ≤ 1`:
  let M_c : ℝ := 2 * Real.sqrt (C_mv * (4 * δ_E + 1) / c_t_min) + C_X_max / (2 * Real.pi)
  have hMc_nn : 0 ≤ M_c := by positivity
  refine ⟨δ_E, hδE_pos, fun {ε} hε => ?_⟩
  -- Choose chart oscillation tolerance `r_osc > 0` so `4π * B_ω_max * r_osc * (2 * M_c) ≤ ε / 2`!
  let r_osc : ℝ := ε / (16 * Real.pi * (B_ω_max + 1) * (M_c + 1))
  have hrosc_pos : 0 < r_osc := by positivity
  -- Uniform continuity of `chartAt E (g.idx y)` on compact `closedBall y (3 * r_y y / 2)` for each `y ∈ S`:
  have hch_uc : ∀ y : X, ∃ η_y > 0, ∀ x₁ x₂ : X,
      dist x₁ y ≤ 3 * r_y y / 2 → dist x₂ y ≤ 3 * r_y y / 2 → dist x₁ x₂ < η_y →
        ‖chartAt E (g.idx y) x₁ - chartAt E (g.idx y) x₂‖ ≤ r_osc := by
    intro y
    set p := g.idx y
    have hcont : ContinuousOn (chartAt E p) (Metric.closedBall y (3 * r_y y / 2)) :=
      (chartAt E p).continuousOn.mono fun x hx => (g.near y x (by
        have h1 : dist x y ≤ 3 * r_y y / 2 := Metric.mem_closedBall.1 hx
        have h2 : r_y y ≤ g.δ₁ / 4 := (hry_le y).trans (min_le_right _ _)
        linarith only [h1, h2, g.δ₁le, g.ℓpos])).1
    have huc := (isCompact_closedBall y (3 * r_y y / 2)).uniformContinuousOn_of_continuous hcont
    obtain ⟨δ_u, hδu, hmap⟩ := Metric.uniformContinuousOn_iff.1 huc r_osc hrosc_pos
    exact ⟨δ_u, hδu, fun x₁ x₂ h1 h2 h12 => by
      have := hmap x₁ (Metric.mem_closedBall.2 h1) x₂ (Metric.mem_closedBall.2 h2) h12
      rw [dist_eq_norm] at this; exact this.le⟩
  choose η_y hηy_pos hηy using hch_uc
  obtain ⟨η_ch, hηch_pos, hηch⟩ : ∃ η_ch > 0, ∀ y ∈ S, η_ch ≤ η_y y := by
    by_cases hSne : S.Nonempty
    · exact ⟨S.inf' hSne η_y, (Finset.lt_inf'_iff hSne).2 fun y _ => hηy_pos y, fun y hy => Finset.inf'_le η_y hy⟩
    · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  let η : ℝ := min r_net η_ch
  have hη_pos : 0 < η := lt_min hr_net_pos hηch_pos
  let N : Set (X × X) := {q : X × X | dist q.1 q.2 < η}
  have hN_open : IsOpen N := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hN_diag : Set.diagonal X ⊆ N := fun q hq => by
    change dist q.1 q.2 < η; rw [Set.mem_diagonal_iff.1 hq, dist_self]; exact hη_pos
  obtain ⟨T_bn, r_bn, hTbn_pos, hrbn_pos, hbn_osc⟩ := hbn N hN_open hN_diag
  let T : ℝ := T_bn + 2
  have hT_pos : 0 < T := by positivity
  let r₀ : ℝ := min (min 1 r_bn) (Real.sqrt (ε / (4 * Real.pi * (C_am + 1))))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min zero_lt_one hrbn_pos) (Real.sqrt_pos.2 (by positivity))
  refine ⟨r₀, T, hr₀_pos, hT_pos, fun ℓ t₀ r hℓ u ρ₁ ρ₂ hρ₁ hrρ₂ hgap hu hE => ?_⟩
  have hρ₂_pos : 0 < ρ₂ := by
    have h1 : 0 < Real.exp T * ρ₁ := mul_pos (Real.exp_pos T) hρ₁
    have h2 : 0 < Real.exp (-T) * ρ₂ := h1.trans hgap
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (-T))).1 h2
  -- Step 1: Rescale `ζ ↦ ρ₂ * ζ` so the outer radius is `1` and the scale parameter is `r' := ρ₂ * r ≤ r₀ ≤ 1`!
  let r' : ℝ := ρ₂ * r
  have hr'_le_r₀ : r' ≤ r₀ := by simpa only [r', mul_comm] using hrρ₂
  have hr'_le_1 : r' ≤ 1 := hr'_le_r₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr'_le_rbn : r' ≤ r_bn := hr'_le_r₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr'_nn : 0 ≤ r' := mul_nonneg hρ₂_pos.le hℓ.1
  let ℓ' : ℝ → AN.FloerSimplex n := fun s => ℓ (0 + ρ₂ * s)
  have hℓ' : IsRescaledMorsePath r' ℓ' := isRescaledMorsePath_shift_scale hℓ hρ₂_pos.le hr'_le_1
  let φ_sc : ℂ → ℂ := fun ζ => ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + (ρ₂ : ℂ) * ζ
  let u' : ℂ → X := u ∘ φ_sc
  have hφ_eq : ∀ ζ : ℂ, φ_sc ζ = (ρ₂ : ℂ) * ζ := fun ζ => by simp [φ_sc]
  let ρ₁' : ℝ := ρ₁ / ρ₂
  have hρ₁'_pos : 0 < ρ₁' := div_pos hρ₁ hρ₂_pos
  have hgap' : Real.exp T * ρ₁' < Real.exp (-T) := by
    dsimp only [ρ₁']
    rw [mul_div_assoc', div_lt_iff₀ hρ₂_pos]
    exact hgap
  have hopen_out : IsOpen {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpre_out : φ_sc ⁻¹' {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} = {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    ext ζ; simp only [Set.mem_preimage, Set.mem_setOf_eq, hφ_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ₂_pos.le, ρ₁']
    rw [div_lt_iff₀ hρ₂_pos, mul_comm ‖ζ‖ ρ₂]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith only [h2, hρ₂_pos]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith only [h2, hρ₂_pos]⟩
  have hu' : IsRescaledFloerOn σ ℓ' t₀ r' u' {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    have h1 := isRescaledFloerOn_shift_scale (s₀ := 0) (t₁ := 0) (lam := ρ₂) hopen_out hu
    simp only [mul_zero, add_zero] at h1
    rwa [hpre_out] at h1
  have himg_out : φ_sc '' {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} = {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} := by
    ext z; constructor
    · rintro ⟨ζ, hζ, rfl⟩; rw [← hpre_out] at hζ; exact hζ
    · intro hz; refine ⟨((ρ₂⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
      · have hmem : φ_sc (((ρ₂⁻¹ : ℝ) : ℂ) * z) ∈ {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} := by
          rw [hφ_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ₂_pos.ne', Complex.ofReal_one, one_mul]
          exact hz
        exact hpre_out ▸ hmem
      · rw [hφ_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ₂_pos.ne', Complex.ofReal_one, one_mul]
  have hmeas_out' : MeasurableSet {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hE' : rescaledFloerEnergy σ ℓ' t₀ r' u' {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} ≤ ENNReal.ofReal δ_E := by
    have h1 := rescaledFloerEnergy_shift_scale (σ := σ) (ℓ := ℓ) (t₀ := t₀) (r := r)
      (s₀ := 0) (t₁ := 0) (lam := ρ₂) hρ₂_pos hopen_out hu.1 hmeas_out'
      (fun ζ hζ => by rw [← hpre_out] at hζ; exact hζ)
    simp only [mul_zero, add_zero] at h1
    rw [h1, himg_out]; exact hE
  -- Also reduce the goal via `rescaledFloerEnergy_shift_scale` on `{e^T ρ₁' < ‖ζ‖ < e^{-T}}`!
  let R₁ : ℝ := Real.exp T * ρ₁'
  let R₂ : ℝ := Real.exp (-T)
  have hR₁_pos : 0 < R₁ := mul_pos (Real.exp_pos T) hρ₁'_pos
  have hR₁₂ : R₁ < R₂ := hgap'
  have hmeas_in' : MeasurableSet {ζ : ℂ | R₁ < ‖ζ‖ ∧ ‖ζ‖ < R₂} :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet
  have himg_in : φ_sc '' {ζ : ℂ | R₁ < ‖ζ‖ ∧ ‖ζ‖ < R₂} =
      {z : ℂ | Real.exp T * ρ₁ < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * ρ₂} := by
    ext z; constructor
    · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
      simp only [Set.mem_setOf_eq, hφ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₂_pos.le]
      dsimp only [R₁, R₂, ρ₁'] at h1 h2
      rw [mul_div_assoc', div_lt_iff₀ hρ₂_pos] at h1
      exact ⟨by linarith only [h1], by nlinarith only [h2, hρ₂_pos]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨((ρ₂⁻¹ : ℝ) : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
      · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ₂_pos).le, R₁, ρ₁']
        rw [inv_mul_eq_div, mul_div_assoc']
        exact div_lt_div_of_pos_right h1 hρ₂_pos
      · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hρ₂_pos).le, R₂]
        rw [inv_mul_eq_div, div_lt_iff₀ hρ₂_pos]; exact h2
      · rw [hφ_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ₂_pos.ne', Complex.ofReal_one, one_mul]
  have hgoal_eq : rescaledFloerEnergy σ ℓ t₀ r u {z : ℂ | Real.exp T * ρ₁ < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * ρ₂} =
      rescaledFloerEnergy σ ℓ' t₀ r' u' {ζ : ℂ | R₁ < ‖ζ‖ ∧ ‖ζ‖ < R₂} := by
    have h1 := rescaledFloerEnergy_shift_scale (σ := σ) (ℓ := ℓ) (t₀ := t₀) (r := r)
      (s₀ := 0) (t₁ := 0) (lam := ρ₂) hρ₂_pos hopen_out hu.1 hmeas_in'
      (fun ζ ⟨hζ1, hζ2⟩ => by
        have hζ_mem : ζ ∈ {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
          have heT_gt1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT_pos
          have hemT_lt1 : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hT_pos)
          exact ⟨lt_of_le_of_lt (by dsimp only [R₁]; nlinarith only [heT_gt1, hρ₁'_pos]) hζ1, hζ2.trans hemT_lt1⟩
        have hφ_mem : φ_sc ζ ∈ {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} := by
          rw [← Set.mem_preimage, hpre_out]; exact hζ_mem
        simpa [φ_sc] using hφ_mem)
    simp only [mul_zero, add_zero] at h1
    rw [← himg_in, ← h1]
  rw [hgoal_eq]
  -- Step 2: Apply `hLF.bubbleNeck` on `{ρ₁' < ‖ζ‖ < 1}` to confine `u'` on `{R₁ ≤ ‖ζ‖ ≤ R₂}` to a single chart ball!
  have hR₁_bn : Real.exp T_bn * ρ₁' < R₁ := by
    dsimp only [R₁, T]
    have h1 : Real.exp T_bn < Real.exp (T_bn + 2) := Real.exp_lt_exp.2 (by linarith)
    exact mul_lt_mul_of_pos_right h1 hρ₁'_pos
  have hR₂_bn : R₂ < Real.exp (-T_bn) * 1 := by
    dsimp only [R₂, T]; rw [mul_one]
    exact Real.exp_lt_exp.2 (by linarith)
  have hE'_bn : rescaledFloerEnergy σ ℓ' t₀ r' u' {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} ≤ ENNReal.ofReal δ_bn :=
    hE'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hosc_bn : ∀ z w : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → R₁ ≤ ‖w‖ → ‖w‖ ≤ R₂ → dist (u' z) (u' w) < η :=
    fun z w hz1 hz2 hw1 hw2 =>
      hbn_osc ℓ' t₀ r' hℓ' hr'_le_rbn u' ρ₁' 1 hρ₁'_pos (by simpa [mul_one] using hr'_le_rbn) hu' hE'_bn
        z w (hR₁_bn.trans_le hz1) (hz2.trans_lt hR₂_bn) (hR₁_bn.trans_le hw1) (hw2.trans_lt hR₂_bn)
  let z₀ : ℂ := (R₁ : ℂ)
  have hz₀_norm : ‖z₀‖ = R₁ := by simp [z₀, Real.norm_of_nonneg hR₁_pos.le]
  obtain ⟨y, hyS, hy_dist⟩ := hS (u' z₀)
  set p := g.idx y
  let W_y : Set E := Metric.ball (chartAt E p y) (ρ_y' y)
  have hWy_conv : Convex ℝ W_y := convex_ball _ _
  have hWy_open : IsOpen W_y := Metric.isOpen_ball
  have hWy_sub : W_y ⊆ (chartAt E p).target := fun a ha =>
    ((Metric.closedBall_subset_closedBall (by linarith only [g.rpos p])).trans (g.sub y)) (hρy'_sub y a ha)
  have hu'_dist_y : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → dist (u' z) y < 3 * r_y y / 2 := fun z hz1 hz2 => by
    have h1 := hosc_bn z z₀ hz1 hz2 (hz₀_norm ▸ le_rfl) (hz₀_norm ▸ hR₁₂.le)
    have htri := dist_triangle (u' z) (u' z₀) y
    have hη1 : η ≤ r_y y / 2 := (min_le_left _ _).trans (hr_net_le y hyS)
    linarith only [htri, h1, hy_dist, hη1, hry_pos y]
  have hu'_ell : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → dist (u' z) y < g.ℓ := fun z hz1 hz2 => by
    have h1 := hu'_dist_y z hz1 hz2
    have h2 : r_y y ≤ g.δ₁ / 4 := (hry_le y).trans (min_le_right _ _)
    linarith only [h1, h2, g.δ₁le, g.ℓpos]
  have hu'_src : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → u' z ∈ (chartAt E p).source := fun z hz1 hz2 =>
    (g.near y (u' z) (hu'_ell z hz1 hz2)).1
  have hu'_W : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → chartAt E p (u' z) ∈ W_y := fun z hz1 hz2 =>
    hry_map y (u' z) (by linarith only [hu'_dist_y z hz1 hz2, hry_pos y])
  have hu'_osc : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ →
      ‖chartAt E p (u' z) - chartAt E p (u' z₀)‖ ≤ r_osc := fun z hz1 hz2 => by
    have h1 := hosc_bn z z₀ hz1 hz2 (hz₀_norm ▸ le_rfl) (hz₀_norm ▸ hR₁₂.le)
    have h1' : dist (u' z) (u' z₀) < η_y y := lt_of_lt_of_le h1 ((min_le_right _ _).trans (hηch y hyS))
    exact hηy y (u' z) (u' z₀) (hu'_dist_y z hz1 hz2).le
      (by linarith only [hy_dist, hry_pos y]) h1'
  -- Step 3: Mean-value derivative bound `‖fderiv (chart ∘ u') z‖ ≤ M_c / R` on BOTH `‖z‖ = R₁` and `‖z‖ = R₂`!
  have hopen_out' : IsOpen {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have he2_gt2 : (2 : ℝ) < Real.exp 2 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith only [h1]
  have hR₁_gt2 : 2 * ρ₁' < R₁ := by
    dsimp only [R₁, T]
    have h1 : Real.exp 2 < Real.exp (T_bn + 2) := Real.exp_lt_exp.2 (by linarith only [hTbn_pos])
    nlinarith only [he2_gt2, h1, hρ₁'_pos]
  have hR₂_lt_half : R₂ < 1 / 2 := by
    dsimp only [R₂, T]
    rw [Real.exp_neg, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
    have h1 : Real.exp 2 < Real.exp (T_bn + 2) := Real.exp_lt_exp.2 (by linarith only [hTbn_pos])
    linarith only [he2_gt2, h1]
  have hbdry_fderiv : ∀ {R : ℝ}, R₁ ≤ R → R ≤ R₂ → ∀ z : ℂ, ‖z‖ = R →
      ‖fderiv ℝ (fun w : ℂ => chartAt E p (u' w)) z‖ ≤ M_c / R := by
    intro R hR1 hR2 z hzR
    have hR_pos : 0 < R := hR₁_pos.trans_le hR1
    have hR_le1 : R ≤ 1 := by linarith only [hR2, hR₂_lt_half]
    have hball_sub : Metric.ball z (R / 2) ⊆ {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
      intro w hw
      have hdist : ‖w - z‖ < R / 2 := Metric.mem_ball.1 hw
      have hlo : R / 2 < ‖w‖ := by
        have htri := norm_sub_norm_le z w
        rw [norm_sub_rev] at htri; linarith only [htri, hdist, hzR]
      have hhi : ‖w‖ < 3 * R / 2 := by
        have htri := norm_add_le (w - z) z
        rw [sub_add_cancel] at htri; linarith only [htri, hdist, hzR]
      exact ⟨by linarith only [hlo, hR1, hR₁_gt2], by linarith only [hhi, hR2, hR₂_lt_half]⟩
    have hE_ball : rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2)) ≤ ENNReal.ofReal δ_E :=
      (lintegral_mono_set hball_sub).trans hE'
    have hE_mv : rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2)) ≤ ENNReal.ofReal δ_mv :=
      hE_ball.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hmv_z := hmv ℓ' t₀ r' hℓ' u' z (R / 2) (half_pos hR_pos) (by linarith only [hR_le1])
      ⟨hu'.1.mono hball_sub, fun w hw => hu'.2 w (hball_sub hw)⟩ hE_mv
    have htoReal : (rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2))).toReal ≤ δ_E := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_ball
      rwa [ENNReal.toReal_ofReal hδE_pos.le] at h1
    have hdens_le : rescaledFloerDensity σ ℓ' t₀ r' u' z ≤ C_mv * (4 * δ_E + 1) / R ^ 2 := by
      have h1 : (rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2))).toReal / (R / 2) ^ 2 + r' ^ 2 ≤
          (4 * δ_E + 1) / R ^ 2 := by
        have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
        have hr2_le : r' ^ 2 ≤ 1 / R ^ 2 := by
          rw [le_div_iff₀ hR2_pos]
          have h1' : r' ^ 2 ≤ 1 := by nlinarith only [hr'_nn, hr'_le_1]
          have h2' : R ^ 2 ≤ 1 := by nlinarith only [hR_pos, hR_le1]
          nlinarith only [h1', h2']
        have hterm1 : (rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2))).toReal / (R / 2) ^ 2 ≤
            4 * δ_E / R ^ 2 := by
          have hdiv : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
          rw [hdiv, div_div_eq_mul_div, mul_comm _ 4]
          exact div_le_div_of_nonneg_right (by linarith only [htoReal]) hR2_pos.le
        rw [add_div]
        linarith only [hterm1, hr2_le]
      calc rescaledFloerDensity σ ℓ' t₀ r' u' z
          ≤ C_mv * ((rescaledFloerEnergy σ ℓ' t₀ r' u' (Metric.ball z (R / 2))).toReal / (R / 2) ^ 2 + r' ^ 2) := hmv_z
        _ ≤ C_mv * ((4 * δ_E + 1) / R ^ 2) := mul_le_mul_of_nonneg_left h1 hC_mv_pos.le
        _ = C_mv * (4 * δ_E + 1) / R ^ 2 := by ring
    have hz_in : z ∈ {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := hball_sub (Metric.mem_ball_self (half_pos hR_pos))
    have hfd := chart_fderiv_bound_of_rescaledDensity (hct_pos y) (htame y) (hCX y)
      hr'_nn hopen_out' hu' hz_in (hu'_ell z (hzR ▸ hR1) (hzR ▸ hR2)) hdens_le
    have hct_ge : c_t_min ≤ c_t y := hct_min y hyS
    have hCX_le : C_X y ≤ C_X_max := Finset.single_le_sum (fun z' _ => hCX_nn z') hyS
    have hsqrt_le : Real.sqrt (C_mv * (4 * δ_E + 1) / R ^ 2 / c_t y) ≤
        Real.sqrt (C_mv * (4 * δ_E + 1) / c_t_min) / R := by
      have hdiv_eq : C_mv * (4 * δ_E + 1) / R ^ 2 / c_t y = (C_mv * (4 * δ_E + 1) / c_t y) / R ^ 2 := by ring
      have hcty_pos : 0 < c_t y := hct_pos y
      rw [hdiv_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hR_pos.le]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by positivity) hct_min_pos hct_ge)) hR_pos.le
    have hX_le : r' * C_X y / (2 * Real.pi) ≤ (C_X_max / (2 * Real.pi)) / R := by
      have h1 : r' * C_X y ≤ C_X_max := by nlinarith only [hr'_nn, hr'_le_1, hCX_nn y, hCX_le]
      have h2 : C_X_max / (2 * Real.pi) ≤ (C_X_max / (2 * Real.pi)) / R :=
        le_div_self (by positivity) hR_pos hR_le1
      have h3 : r' * C_X y / (2 * Real.pi) ≤ C_X_max / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith only [h2, h3]
    calc ‖fderiv ℝ (fun w : ℂ => chartAt E p (u' w)) z‖
        ≤ 2 * Real.sqrt (C_mv * (4 * δ_E + 1) / R ^ 2 / c_t y) + r' * C_X y / (2 * Real.pi) := hfd
      _ ≤ 2 * (Real.sqrt (C_mv * (4 * δ_E + 1) / c_t_min) / R) + (C_X_max / (2 * Real.pi)) / R :=
          add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hX_le
      _ = M_c / R := by dsimp only [M_c]; ring
  -- Step 4: Apply `LocalStokes.symp_integral_annulus_le` and `exists_am_gm_bound` via polar integration!
  have hsub_out' : {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} ⊆ {ζ : ℂ | ρ₁' < ‖ζ‖ ∧ ‖ζ‖ < 1} := fun z ⟨hz1, hz2⟩ =>
    ⟨by linarith only [hz1, hR₁_gt2, hρ₁'_pos], by linarith only [hz2, hR₂_lt_half]⟩
  have hBω_le : B_ω y ≤ B_ω_max := Finset.single_le_sum (fun z' _ => hBω_nn z') hyS
  have hsymp := symp_integral_annulus_le (M := M) p hWy_conv hWy_open hWy_sub hBωm_nn
    (fun a ha => (hBω y a (hρy'_sub y a ha)).trans hBω_le)
    (hu'_W z₀ (hz₀_norm ▸ le_rfl) (hz₀_norm ▸ hR₁₂.le))
    hR₁_pos hR₁₂.le hopen_out' hsub_out' hu'.1 hu'_src hu'_W
    hrosc_pos.le (div_nonneg hMc_nn hR₁_pos.le) (div_nonneg hMc_nn (hR₁_pos.trans hR₁₂).le)
    hu'_osc (hbdry_fderiv le_rfl hR₁₂.le) (hbdry_fderiv hR₁₂.le le_rfl)
  have hsymp_quarter : ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ρ * M.symp.omega (u' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) Complex.I) ≤ ε / 4 := by
    have hMsum : M_c / R₁ * R₁ + M_c / R₂ * R₂ = 2 * M_c := by
      rw [div_mul_cancel₀ _ hR₁_pos.ne', div_mul_cancel₀ _ (hR₁_pos.trans hR₁₂).ne']; ring
    rw [hMsum] at hsymp
    refine hsymp.trans ?_
    dsimp only [r_osc]
    have hden : 0 < 16 * Real.pi * (B_ω_max + 1) * (M_c + 1) := by positivity
    rw [show 2 * Real.pi * B_ω_max * (ε / (16 * Real.pi * (B_ω_max + 1) * (M_c + 1))) * (2 * M_c) =
        (4 * Real.pi * B_ω_max * M_c * ε) / (16 * Real.pi * (B_ω_max + 1) * (M_c + 1)) by ring]
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    have hprod : B_ω_max * M_c ≤ (B_ω_max + 1) * (M_c + 1) := by nlinarith only [hBωm_nn, hMc_nn]
    have hmul : 4 * Real.pi * (B_ω_max * M_c) * ε ≤ 4 * Real.pi * ((B_ω_max + 1) * (M_c + 1)) * ε := by
      have hpiε : 0 ≤ 4 * Real.pi * ε := by positivity
      nlinarith only [hprod, hpiε]
    linarith only [hmul]
  -- Continuity of `rescaledFloerDensity` and `symp` on `{R₁ ≤ ‖z‖ ≤ R₂}` (inside single chart `p`!):
  set f : ℂ → E := fun w => chartAt E p (u' w)
  set φ := extChartAt 𝓘(ℝ, E) p
  have hf_sm : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → ContDiffAt ℝ ∞ f z := fun z hz1 hz2 =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (n := ∞) (hu'_src z hz1 hz2)).comp z
      (hu'.1.contMDiffAt (hopen_out'.mem_nhds (hsub_out' ⟨hz1, hz2⟩))))
  have hform_pt : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ →
      M.symp.omega (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z Complex.I) =
      Target.form M p (f z) (fderiv ℝ f z (1 : ℂ)) (fderiv ℝ f z Complex.I) := by
    intro z hz1 hz2
    have hsrc := hu'_src z hz1 hz2
    have htgt : f z ∈ (chartAt E p).target := hWy_sub (hu'_W z hz1 hz2)
    have hinv_pt : (chartAt E p).symm (f z) = u' z := (chartAt E p).left_inv hsrc
    have has : u' z ∈ φ.source := by rw [extChartAt_source]; exact hsrc
    have hu'_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z :=
      (hu'.1.contMDiffAt (hopen_out'.mem_nhds (hsub_out' ⟨hz1, hz2⟩))).mdifferentiableAt (by simp)
    have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (u' z) :=
      (contMDiffAt_extChartAt' (n := ∞) hsrc).mdifferentiableAt (by simp)
    have hfd_f : ∀ v : ℂ, fderiv ℝ f z v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z v) := fun v => by
      have h1 := DFunLike.congr_fun (mfderiv_comp z hch_md hu'_md) v
      rw [mfderiv_eq_fderiv] at h1; exact h1
    have hinv_d : ∀ v : ℂ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z) (fderiv ℝ f z v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z v := fun v => by
      rw [hfd_f v]
      have hf_eq : f z = φ (u' z) := rfl
      rw [hf_eq]
      exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.chartEquiv
        𝓘(ℝ, E) p has).symm_apply_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z v)
    rw [Target.form_apply, Target.chart_form M p htgt, hinv_d (1 : ℂ), hinv_d Complex.I, hinv_pt]
  have hsymp_cont : ContinuousOn (fun w : ℂ =>
      M.symp.omega (u' w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' w (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' w Complex.I))
      {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
    refine ContinuousOn.congr (fun z hz => ?_) (fun z hz => hform_pt z hz.1 hz.2)
    have hsm := hf_sm z hz.1 hz.2
    have htgt : f z ∈ (chartAt E p).target := hWy_sub (hu'_W z hz.1 hz.2)
    have hc_form : ContinuousAt (fun w => Target.form M p (f w)) z :=
      ((Target.form_smooth M p).continuousOn.continuousAt
        ((chartAt E p).open_target.mem_nhds htgt)).comp hsm.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ f) z :=
      (hsm.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).continuousAt
    exact (ca_apply (ca_apply hc_form (ca_apply hc_dv continuousAt_const))
      (ca_apply hc_dv continuousAt_const)).continuousWithinAt
  have hdens_cont : ContinuousOn (rescaledFloerDensity σ ℓ' t₀ r' u') {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
    obtain ⟨FJ, hFJ_sm, hFJ_eq⟩ := σ.complex_smooth
    have hI2 : IsManifold 𝓘(ℝ, E) ((1 : WithTop ℕ∞) + 1) X := M.symp.manifold.of_le (WithTop.coe_le_coe.2 le_top)
    have hT_fwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source)
        (Bundle.TotalSpace.proj ⁻¹' (chartAt E p).source) :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p) (n := 1 + 1)).contMDiffOn_tangentMapWithin
        (m := 1) le_rfl (chartAt E p).open_source.uniqueMDiffOn
    have hT_bwd : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1 (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target)
        (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := p) (n := 1 + 1)).contMDiffOn_tangentMapWithin
        (m := 1) le_rfl (isOpen_extChartAt_target p).uniqueMDiffOn
    have hcon : Set.EqOn (rescaledFloerDensity σ ℓ' t₀ r' u') (fun z : ℂ =>
        Target.form M p (f z) (fderiv ℝ f z (1 : ℂ))
          (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
            (FJ ((ℓ' z.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
              ⟨f z, fderiv ℝ f z (1 : ℂ)⟩))).2)
        {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
      intro z hz
      have h1 := (rescaledFloerDensity_eq_symp_add_ham hu' (hsub_out' hz)).1
      have hsrc := hu'_src z hz.1 hz.2
      have htgt : f z ∈ (chartAt E p).target := hWy_sub (hu'_W z hz.1 hz.2)
      have hat : f z ∈ φ.target := by rw [Target.ext_target]; exact htgt
      have hinv_pt : φ.symm (f z) = u' z := (chartAt E p).left_inv hsrc
      have has : u' z ∈ φ.source := by rw [extChartAt_source]; exact hsrc
      have hu'_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z :=
        (hu'.1.contMDiffAt (hopen_out'.mem_nhds (hsub_out' hz))).mdifferentiableAt (by simp)
      have hch_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (u' z) :=
        (contMDiffAt_extChartAt' (n := ∞) hsrc).mdifferentiableAt (by simp)
      have hvs_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (f z) (fderiv ℝ f z (1 : ℂ)) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ) := by
        have hfd := DFunLike.congr_fun (mfderiv_comp z hch_md hu'_md) (1 : ℂ)
        rw [mfderiv_eq_fderiv] at hfd
        change fderiv ℝ f z (1 : ℂ) = _ at hfd
        rw [hfd]
        exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.chartEquiv
          𝓘(ℝ, E) p has).symm_apply_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))
      have htb : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨f z, fderiv ℝ f z (1 : ℂ)⟩ =
          ⟨u' z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ)⟩ := by
        refine Bundle.TotalSpace.ext hinv_pt ?_
        change HEq (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (f z) (fderiv ℝ f z (1 : ℂ)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))
        rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hat]
        exact heq_of_eq hvs_eq
      dsimp only
      rw [htb, hFJ_eq (ℓ' z.re) (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))]
      have htf : (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
          ⟨u' z, (σ.almostComplex (ℓ' z.re)).endo (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))⟩).2 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u' z)
            ((σ.almostComplex (ℓ' z.re)).endo (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))) := by
        simp only [tangentMapWithin, mfderivWithin_of_isOpen (chartAt E p).open_source hsrc]
      rw [htf]
      change rescaledFloerDensity σ ℓ' t₀ r' u' z = Target.form M p (f z) (fderiv ℝ f z (1 : ℂ))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u' z)
          ((σ.almostComplex (ℓ' z.re)).endo (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ))))
      rw [Target.form_apply, Target.chart_form M p htgt]
      have hinv2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (f z)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u' z)
            ((σ.almostComplex (ℓ' z.re)).endo (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ)))) =
          (σ.almostComplex (ℓ' z.re)).endo (u' z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ)) :=
        (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.chartEquiv
          𝓘(ℝ, E) p has).symm_apply_apply _
      rw [hinv2]
      change rescaledFloerDensity σ ℓ' t₀ r' u' z = (M.symp.omega (φ.symm (f z)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (f z) (fderiv ℝ f z (1 : ℂ)))
        (((σ.almostComplex (ℓ' z.re)).endo (u' z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' z (1 : ℂ)))
      rw [hvs_eq, hinv_pt]
      exact h1
    refine ContinuousOn.congr (fun z hz => ?_) hcon
    have hsm := hf_sm z hz.1 hz.2
    have htgt : f z ∈ (chartAt E p).target := hWy_sub (hu'_W z hz.1 hz.2)
    have hat : f z ∈ φ.target := by rw [Target.ext_target]; exact htgt
    have hc_form : ContinuousAt (fun w => Target.form M p (f w)) z :=
      ((Target.form_smooth M p).continuousOn.continuousAt
        ((chartAt E p).open_target.mem_nhds htgt)).comp hsm.continuousAt
    have hc_dv : ContinuousAt (fderiv ℝ f) z :=
      (hsm.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).continuousAt
    have hc_vs : ContinuousAt (fun w => fderiv ℝ f w (1 : ℂ)) z := ca_apply hc_dv continuousAt_const
    have hc_mk : ContinuousAt (fun w => (⟨f w, fderiv ℝ f w (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, E) E)) z := by
      let mkp : ℂ → E × E := fun w => (f w, fderiv ℝ f w (1 : ℂ))
      have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent 0
          (fun v : E × E => (⟨v.1, v.2⟩ : TangentBundle 𝓘(ℝ, E) E)) (mkp z) :=
        (Bundle.contMDiffAt_totalSpace _ _).2
          ⟨contMDiffAt_fst, by simpa [trivializationAt_model_space_apply] using contMDiffAt_snd⟩
      have h2 : ContinuousAt mkp z := hsm.continuousAt.prod hc_vs
      exact ContinuousAt.comp h1.continuousAt h2
    have hc_bwd : ContinuousAt (fun w => tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
        ⟨f w, fderiv ℝ f w (1 : ℂ)⟩) z :=
      (hT_bwd.continuousOn.continuousAt ((isOpen_extChartAt_target p).preimage
        (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))) |>.mem_nhds hat)).comp hc_mk
    have hc_FJ : ContinuousAt (fun w => FJ ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
        ⟨f w, fderiv ℝ f w (1 : ℂ)⟩)) z := by
      have hpair : ContinuousAt (fun w : ℂ => ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨f w, fderiv ℝ f w (1 : ℂ)⟩)) z :=
        (hℓ'.2.2.1.continuous.comp Complex.continuous_re).continuousAt.prod hc_bwd
      have hmem_FJ : ((ℓ' z.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨f z, fderiv ℝ f z (1 : ℂ)⟩) ∈ AN.floerSimplex n ×ˢ Set.univ := ⟨(ℓ' z.re).property, trivial⟩
      exact (hFJ_sm.continuousOn _ hmem_FJ).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair.tendsto
          (Filter.Eventually.of_forall fun w => ⟨(ℓ' w.re).property, trivial⟩))
    have hc_fwd : ContinuousAt (fun w => tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
        (FJ ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨f w, fderiv ℝ f w (1 : ℂ)⟩))) z := by
      let fFJ : ℂ → TangentBundle 𝓘(ℝ, E) X := fun w =>
        FJ ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨f w, fderiv ℝ f w (1 : ℂ)⟩)
      have hproj_in : (fFJ z).1 ∈ (chartAt E p).source := by
        have h1 : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨f z, fderiv ℝ f z (1 : ℂ)⟩ =
            ⟨φ.symm (f z), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (f z) (fderiv ℝ f z (1 : ℂ))⟩ := by
          refine Bundle.TotalSpace.ext rfl ?_
          change HEq (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (f z) (fderiv ℝ f z (1 : ℂ)))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (f z) (fderiv ℝ f z (1 : ℂ)))
          rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hat]
        change (FJ ((ℓ' z.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target ⟨f z, fderiv ℝ f z (1 : ℂ)⟩)).1 ∈ _
        rw [h1, hFJ_eq (ℓ' z.re) (φ.symm (f z)) _]
        have := φ.map_target hat; rwa [extChartAt_source] at this
      have hT_at : ContinuousAt (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source) (fFJ z) :=
        hT_fwd.continuousOn.continuousAt (((chartAt E p).open_source.preimage
          (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : X → Type _))).mem_nhds hproj_in)
      change ContinuousAt (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source ∘ fFJ) z
      exact hT_at.comp hc_FJ
    have hc_snd : ContinuousAt (fun w => (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
        (FJ ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
          ⟨f w, fderiv ℝ f w (1 : ℂ)⟩))).2) z := by
      let f_fwd : ℂ → TangentBundle 𝓘(ℝ, E) E := fun w =>
        tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ (chartAt E p).source
          (FJ ((ℓ' w.re).val, tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
            ⟨f w, fderiv ℝ f w (1 : ℂ)⟩))
      have h2 := (Bundle.contMDiffAt_totalSpace _ _).1
        (contMDiffAt_id (I := 𝓘(ℝ, E).tangent) (n := 0) (x := f_fwd z))
      have h2' : ContinuousAt (fun v : TangentBundle 𝓘(ℝ, E) E => (v.2 : E)) (f_fwd z) := by
        simpa [trivializationAt_model_space_apply] using h2.2.continuousAt
      change ContinuousAt ((fun v : TangentBundle 𝓘(ℝ, E) E => (v.2 : E)) ∘ f_fwd) z
      exact h2'.comp hc_fwd
    exact (ca_apply (ca_apply hc_form hc_vs) hc_snd).continuousWithinAt
  -- Convert `rescaledFloerEnergy` to polar integral and bound by `2 * (ε / 4) + 2π * C_am * r'^2 ≤ ε`!
  unfold rescaledFloerEnergy
  rw [polar_lintegral_annulus_eq hR₁_pos hR₁₂ hdens_cont
    (fun z hz1 hz2 => rescaledFloerDensity_nonneg hu' (hsub_out' ⟨hz1, hz2⟩))]
  refine ENNReal.ofReal_le_ofReal ?_
  let pol : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
  have hpol_cont : Continuous pol :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hpol_mem : ∀ q ∈ Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      pol q ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := fun q hq => by
    have hnorm : ‖pol q‖ = q.1 := by
      simp only [pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR₁_pos.le.trans hq.1.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨hnorm ▸ hq.1.1, hnorm ▸ hq.1.2⟩
  let g_d : ℝ × ℝ → ℝ := fun q => q.1 * rescaledFloerDensity σ ℓ' t₀ r' u' (pol q)
  let g_s : ℝ × ℝ → ℝ := fun q => q.1 * M.symp.omega (u' (pol q))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' (pol q) (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' (pol q) Complex.I)
  have hgd_cont : ContinuousOn g_d (Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_fst.mul (hdens_cont.comp hpol_cont.continuousOn hpol_mem)
  have hgs_cont : ContinuousOn g_s (Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_fst.mul (hsymp_cont.comp hpol_cont.continuousOn hpol_mem)
  have houter_cont : ∀ (G : ℝ × ℝ → ℝ), ContinuousOn G (Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) →
      IntervalIntegrable (fun ρ => ∫ θ in (0 : ℝ)..(2 * Real.pi), G (ρ, θ)) volume R₁ R₂ := by
    intro G hG
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁₂.le, ← MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    have hmeas : MeasurableSet (Set.Ioc R₁ R₂ ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hind : Integrable ((Set.Ioc R₁ R₂ ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator G)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (MeasureTheory.integrable_indicator_iff hmeas).2
        ((hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    refine hind.integral_prod_left.congr (Filter.Eventually.of_forall fun ρ => ?_)
    by_cases hρ : ρ ∈ Set.Ioc R₁ R₂
    · simp only [Set.indicator_of_mem hρ, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext θ; by_cases hθ : θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) <;> simp [hρ, hθ]
    · simp only [Set.indicator_of_not_mem hρ]
      have h0 : (fun θ => (Set.Ioc R₁ R₂ ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator G (ρ, θ)) = fun _ => 0 := by
        funext θ; simp [hρ]
      rw [h0, MeasureTheory.integral_zero]
  have hinner_int : ∀ (G : ℝ × ℝ → ℝ), ContinuousOn G (Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) →
      ∀ ρ ∈ Set.Icc R₁ R₂, IntervalIntegrable (fun θ => G (ρ, θ)) volume 0 (2 * Real.pi) :=
    fun G hG ρ hρ => ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact hG.comp (f := fun θ => (ρ, θ)) (continuous_const.prod_mk continuous_id).continuousOn
        fun θ hθ => ⟨hρ, hθ⟩)
  have hpoint : ∀ ρ ∈ Set.Icc R₁ R₂,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g_d (ρ, θ) ≤
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), g_s (ρ, θ)) + 4 * Real.pi * C_am * r' ^ 2 * ρ := by
    intro ρ hρ
    have hconst_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * C_am * r' ^ 2 * ρ) =
        4 * Real.pi * C_am * r' ^ 2 * ρ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst_int, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hinner_int g_s hgs_cont ρ hρ).const_mul 2) intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on (by positivity) (hinner_int g_d hgd_cont ρ hρ)
      (((hinner_int g_s hgs_cont ρ hρ).const_mul 2).add intervalIntegrable_const) fun θ hθ => ?_
    have ham := hamgm ℓ' t₀ r' u' _ hr'_nn hr'_le_1 hu' (pol (ρ, θ)) (hsub_out' (hpol_mem (ρ, θ) ⟨hρ, hθ⟩))
    have hρ_nn : 0 ≤ ρ := hR₁_pos.le.trans hρ.1
    dsimp only [g_d, g_s]
    nlinarith only [ham, hρ_nn]
  have hrhs2_int : IntervalIntegrable (fun ρ : ℝ => 4 * Real.pi * C_am * r' ^ 2 * ρ) volume R₁ R₂ :=
    (continuous_const.mul continuous_id).intervalIntegrable R₁ R₂
  have hrhs_int : IntervalIntegrable (fun ρ => 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), g_s (ρ, θ)) +
      4 * Real.pi * C_am * r' ^ 2 * ρ) volume R₁ R₂ :=
    ((houter_cont g_s hgs_cont).const_mul 2).add hrhs2_int
  have hle_tot := intervalIntegral.integral_mono_on hR₁₂.le (houter_cont g_d hgd_cont) hrhs_int hpoint
  rw [intervalIntegral.integral_add ((houter_cont g_s hgs_cont).const_mul 2) hrhs2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle_tot
  have hint_id : ∫ ρ in R₁..R₂, ρ = (R₂ ^ 2 - R₁ ^ 2) / 2 := by
    simp [sub_div]
  rw [hint_id] at hle_tot
  have harea : (R₂ ^ 2 - R₁ ^ 2) / 2 ≤ 1 / 2 := by
    have hR2_le1 : R₂ ≤ 1 := by linarith only [hR₂_lt_half]
    nlinarith only [hR₁_pos, hR₁₂, hR2_le1]
  have hr'sq : r' ^ 2 ≤ ε / (4 * Real.pi * (C_am + 1)) := by
    have h1 : r' ≤ Real.sqrt (ε / (4 * Real.pi * (C_am + 1))) := hr'_le_r₀.trans (min_le_right _ _)
    have h2 : r' ^ 2 ≤ (Real.sqrt (ε / (4 * Real.pi * (C_am + 1)))) ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg hr'_nn, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h1)
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hrem_le : 4 * Real.pi * C_am * r' ^ 2 * ((R₂ ^ 2 - R₁ ^ 2) / 2) ≤ ε / 2 := by
    have h1 : 4 * Real.pi * C_am * r' ^ 2 * ((R₂ ^ 2 - R₁ ^ 2) / 2) ≤
        2 * Real.pi * C_am * (ε / (4 * Real.pi * (C_am + 1))) := by
      have hcoef : 0 ≤ 4 * Real.pi * C_am * r' ^ 2 := by positivity
      calc 4 * Real.pi * C_am * r' ^ 2 * ((R₂ ^ 2 - R₁ ^ 2) / 2)
          ≤ 4 * Real.pi * C_am * r' ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left harea hcoef
        _ = 2 * Real.pi * C_am * r' ^ 2 := by ring
        _ ≤ 2 * Real.pi * C_am * (ε / (4 * Real.pi * (C_am + 1))) := mul_le_mul_of_nonneg_left hr'sq (by positivity)
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [hCam_nn, hε, Real.pi_pos]
  calc ∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi), g_d (ρ, θ)
      ≤ 2 * (∫ ρ in R₁..R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi), g_s (ρ, θ)) +
          4 * Real.pi * C_am * r' ^ 2 * ((R₂ ^ 2 - R₁ ^ 2) / 2) := hle_tot
    _ ≤ 2 * (ε / 4) + ε / 2 := add_le_add (mul_le_mul_of_nonneg_left hsymp_quarter (by norm_num)) hrem_le
    _ = ε := by ring

end SmallAnnulusEnergy

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.QuantizationCore
end
