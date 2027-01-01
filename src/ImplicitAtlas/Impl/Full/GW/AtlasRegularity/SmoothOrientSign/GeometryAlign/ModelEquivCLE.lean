import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.PointEval

/-!
# Closed-graph Banach equivalences between same-order vertical Sobolev models
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivCLE

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

lemma ξ_injective (M : Model a k p) : Function.Injective M.ξ := by
  letI := M.un; letI := M.us
  intro u₁ u₂ h
  have hsub : M.ξ (u₁ - u₂) = M.ξ 0 := by rw [map_sub, map_zero, h, sub_self]
  have hnorm : ‖u₁ - u₂‖ = 0 := by
    rw [M.snorm, hsub, ← M.snorm, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma η_injective (M : Model a k p) : Function.Injective M.η := by
  letI := M.yn; letI := M.ys
  intro y₁ y₂ h
  have hsub : M.η (y₁ - y₂) = M.η 0 := by rw [map_sub, map_zero, h, sub_self]
  have hnorm : ‖y₁ - y₂‖ = 0 := by
    rw [M.tnorm, hsub, ← M.tnorm, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma pointwise_zero (M : Model a k p) :
    EL.ChartSobolevPointwiseCondition k 0 (ENNReal.ofReal p) := by
  have h1 : 1 < p := M.order.1
  have h2 : 2 < ((k : ℝ) - 1) * p := by simpa using M.order.2
  unfold EL.ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)]
  push_cast
  nlinarith

private lemma norm_source_component_le (M : Model a k p) (u : M.U)
    (i : Fin M.H.count) (j : Fin M.H.dim) :
    letI := M.un
    EL.chartSobolevNorm (M.H.core i) k (ENNReal.ofReal p)
      (M.H.source (M.ξ u) i j) ≤ ‖u‖ := by
  letI := M.un
  rw [M.snorm u]
  unfold Cover.norm
  refine le_trans (Finset.single_le_sum
    (f := fun j' => EL.chartSobolevNorm (M.H.core i) k (ENNReal.ofReal p)
      (M.H.source (M.ξ u) i j'))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum
    (f := fun i' => ∑ j', EL.chartSobolevNorm (M.H.core i') k (ENNReal.ofReal p)
      (M.H.source (M.ξ u) i' j'))
    (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

private lemma source_eval_bound (M : Model a k p)
    (i : Fin M.H.count) (j : Fin M.H.dim) {y₀ : EL.PlaneCoord} (hy₀ : y₀ ∈ M.H.core i) :
    letI := M.un
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U, ‖M.H.source (M.ξ u) i j y₀‖ ≤ C * ‖u‖ := by
  letI := M.un
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (M.H.isOpen i) y₀ hy₀
  have hcb : closedBall y₀ (r / 2) ⊆ M.H.core i := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr))
  have hrel : EL.IsChartRelCompact (ball y₀ (r / 2)) (M.H.core i) :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      (closure_ball_subset_closedBall),
      closure_ball_subset_closedBall.trans hcb⟩
  obtain ⟨C, hC, hest⟩ := interiorChartEstimate (M.H.core i) (M.H.isOpen i) k 0
    (ENNReal.ofReal p) (Coords.sobolevExponent M) (pointwise_zero M)
    (ball y₀ (r / 2)) isOpen_ball hrel
  refine ⟨C, hC.le, fun u => ?_⟩
  have hu_mem := (M.source (M.ξ u)).1 ⟨u, rfl⟩ i j
  have h0 := (hest _ hu_mem.1 (contDiffOn_zero.mpr hu_mem.2) y₀
    (subset_closure (Metric.mem_ball_self (half_pos hr)))).1
  exact h0.trans (mul_le_mul_of_nonneg_left (norm_source_component_le M u i j) hC.le)

def evalUCLM (M : Model a k p) (c : a.domain.curve.C) :
    letI := M.un; letI := M.us
    M.U →L[ℝ] V := by
  letI := M.un; letI := M.us; letI := J.ac.manifold
  let evalLin : M.U →ₗ[ℝ] V :=
    { toFun := fun u => (M.ξ u c : V)
      map_add' := fun u₁ u₂ => by simp [map_add]
      map_smul' := fun r u => by simp [map_smul] }
  have hν := a.domain.curve.ν_surjective c
  let z : a.domain.curve.N := hν.choose
  have hz : a.domain.curve.ν z = c := hν.choose_spec
  have hcov := M.H.covers z
  let i : Fin M.H.count := hcov.choose
  have hzs : z ∈ (M.H.coord i).source := hcov.choose_spec.1
  have hy₀ : M.H.coord i z ∈ M.H.core i := hcov.choose_spec.2
  let y₀ : EL.PlaneCoord := M.H.coord i z
  have hsymm_y₀ : (M.H.coord i).symm y₀ = z := (M.H.coord i).left_inv hzs
  let x : X := a.u c
  have hx_src : x ∈ (chartAt V (M.H.center i)).source := by
    have h := M.H.fits i y₀ (subset_closure hy₀)
    rwa [hsymm_y₀, hz] at h
  let chartInv : V →L[ℝ] V :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm (chartAt V (M.H.center i) x)
  have hchart_cancel : ∀ v : V,
      chartInv (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x v) = v := by
    intro v
    have hch := contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := M.H.center i) (H := V) (n := ∞)
    have hchi := contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := M.H.center i) (H := V) (n := ∞)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) x
      ((hchi.mdifferentiableOn (by simp) _ ((chartAt V (M.H.center i)).map_source hx_src)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hx_src)))
      ((hch.mdifferentiableOn (by simp) _ hx_src).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hx_src))
    have hid : ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_source.mem_nhds hx_src)
        (fun q hq => (chartAt V (M.H.center i)).left_inv hq)
    have hmf_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
        ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) x =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) x) := by
      rw [hid.mfderiv_eq, mfderiv_id]
    have h1 := congrArg (fun L => L v) (hcomp.symm.trans hmf_id)
    simpa [chartInv] using h1
  have hbound : ∀ j : Fin M.H.dim,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M.U, ‖M.H.source (M.ξ u) i j y₀‖ ≤ C * ‖u‖ :=
    fun j => source_eval_bound M i j hy₀
  choose C hC_nonneg hC_le using hbound
  let C_tot : ℝ :=
    ‖chartInv‖ * (‖(M.H.frame.symm : (Fin M.H.dim → ℝ) →L[ℝ] V)‖ * (∑ j : Fin M.H.dim, C j))
  refine LinearMap.mkContinuous evalLin C_tot fun u => ?_
  let vec : Fin M.H.dim → ℝ := fun j => M.H.source (M.ξ u) i j y₀
  have hrec : (evalLin u : V) = chartInv (M.H.frame.symm vec) := by
    have hvec : M.H.frame.symm vec =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (M.ξ u c) := by
      apply M.H.frame.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      funext j
      change M.H.source (M.ξ u) i j y₀ = _
      unfold Cover.source Cover.components
      dsimp only
      rw [hsymm_y₀, hz]
    rw [hvec, hchart_cancel]
    rfl
  rw [hrec]
  refine (chartInv.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((M.H.frame.symm : (Fin M.H.dim → ℝ) →L[ℝ] V).le_opNorm vec).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hC_nonneg j)
    (norm_nonneg u))]
  intro j
  refine (hC_le j u).trans ?_
  rw [Finset.sum_mul]
  exact Finset.single_le_sum (f := fun j' => C j' * ‖u‖)
    (fun j' _ => mul_nonneg (hC_nonneg j') (norm_nonneg u)) (Finset.mem_univ j)

@[simp] lemma evalUCLM_apply (M : Model a k p) (c : a.domain.curve.C) (u : M.U) :
    evalUCLM M c u = M.ξ u c := rfl

private def sourceCLM (M₁ M₂ : Model a k p)
    (h12 : ∀ u : M₁.U, M₁.ξ u ∈ Set.range M₂.ξ) :
    letI := M₁.un; letI := M₁.us; letI := M₂.un; letI := M₂.us
    M₁.U →L[ℝ] M₂.U := by
  letI := M₁.un; letI := M₁.us; letI := M₁.uc
  letI := M₂.un; letI := M₂.us; letI := M₂.uc
  let f : M₁.U → M₂.U := fun u => (h12 u).choose
  have hf : ∀ u : M₁.U, M₂.ξ (f u) = M₁.ξ u := fun u => (h12 u).choose_spec
  let T : M₁.U →ₗ[ℝ] M₂.U :=
    { toFun := f
      map_add' := fun u₁ u₂ => ξ_injective M₂ (by rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun r u => ξ_injective M₂ (by simp [hf, map_smul]) }
  have hclosed : IsClosed (T.graph : Set (M₁.U × M₂.U)) := by
    have hset : (T.graph : Set (M₁.U × M₂.U)) =
        ⋂ c : a.domain.curve.C, {p : M₁.U × M₂.U | evalUCLM M₂ c p.2 = evalUCLM M₁ c p.1} := by
      ext ⟨u, v⟩
      simp only [LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_setOf_eq, evalUCLM_apply]
      constructor
      · intro hv c; have hv' : v = f u := hv; rw [hv']; exact congrFun (hf u) c
      · intro h; exact ξ_injective M₂ ((funext h).trans (hf u).symm)
    rw [hset]
    exact isClosed_iInter fun c =>
      isClosed_eq ((evalUCLM M₂ c).continuous.comp continuous_snd)
        ((evalUCLM M₁ c).continuous.comp continuous_fst)
  exact ⟨T, T.continuous_of_isClosed_graph hclosed⟩

def sourceEquivOfRange (M₁ M₂ : Model a k p)
    (h12 : ∀ u : M₁.U, M₁.ξ u ∈ Set.range M₂.ξ)
    (h21 : ∀ v : M₂.U, M₂.ξ v ∈ Set.range M₁.ξ) :
    letI := M₁.un; letI := M₁.us; letI := M₂.un; letI := M₂.us
    M₁.U ≃L[ℝ] M₂.U :=
  letI := M₁.un; letI := M₁.us; letI := M₂.un; letI := M₂.us
  let F := sourceCLM M₁ M₂ h12
  let G := sourceCLM M₂ M₁ h21
  { toLinearEquiv :=
      { toLinearMap := F.toLinearMap
        invFun := G
        left_inv := fun u => ξ_injective M₁ (by
          change M₁.ξ ((h21 (h12 u).choose).choose) = M₁.ξ u
          rw [(h21 _).choose_spec, (h12 u).choose_spec])
        right_inv := fun v => ξ_injective M₂ (by
          change M₂.ξ ((h12 (h21 v).choose).choose) = M₂.ξ v
          rw [(h12 _).choose_spec, (h21 v).choose_spec]) }
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

lemma sourceEquivOfRange_ξ (M₁ M₂ : Model a k p)
    (h12 : ∀ u : M₁.U, M₁.ξ u ∈ Set.range M₂.ξ)
    (h21 : ∀ v : M₂.U, M₂.ξ v ∈ Set.range M₁.ξ) (u : M₁.U) :
    M₂.ξ (sourceEquivOfRange M₁ M₂ h12 h21 u) = M₁.ξ u :=
  (h12 u).choose_spec

private def targetCLM (M₁ M₂ : Model a k p)
    (h12 : ∀ y : M₁.Y, M₁.η y ∈ Set.range M₂.η) :
    letI := M₁.yn; letI := M₁.ys; letI := M₂.yn; letI := M₂.ys
    M₁.Y →L[ℝ] M₂.Y := by
  letI := M₁.yn; letI := M₁.ys; letI := M₁.yc
  letI := M₂.yn; letI := M₂.ys; letI := M₂.yc
  let f : M₁.Y → M₂.Y := fun y => (h12 y).choose
  have hf : ∀ y : M₁.Y, M₂.η (f y) = M₁.η y := fun y => (h12 y).choose_spec
  let T : M₁.Y →ₗ[ℝ] M₂.Y :=
    { toFun := f
      map_add' := fun y₁ y₂ => η_injective M₂ (by rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun r y => η_injective M₂ (by simp [hf, map_smul]) }
  have hclosed : IsClosed (T.graph : Set (M₁.Y × M₂.Y)) := by
    have hset : (T.graph : Set (M₁.Y × M₂.Y)) =
        ⋂ z : a.domain.curve.N, ⋂ w : TangentSpace 𝓘(ℝ, ℂ) z,
          {p : M₁.Y × M₂.Y | evalYCLM M₂ z w p.2 = evalYCLM M₁ z w p.1} := by
      ext ⟨y₁, y₂⟩
      simp only [LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro hy z w; have hy' : y₂ = f y₁ := hy; rw [hy']; exact congrFun (congrFun (hf y₁) z) w
      · intro h
        exact η_injective M₂ ((funext fun z => funext fun w => h z w).trans (hf y₁).symm)
    rw [hset]
    exact isClosed_iInter fun z => isClosed_iInter fun w =>
      isClosed_eq ((evalYCLM M₂ z w).continuous.comp continuous_snd)
        ((evalYCLM M₁ z w).continuous.comp continuous_fst)
  exact ⟨T, T.continuous_of_isClosed_graph hclosed⟩

def targetEquivOfRange (M₁ M₂ : Model a k p)
    (h12 : ∀ y : M₁.Y, M₁.η y ∈ Set.range M₂.η)
    (h21 : ∀ y : M₂.Y, M₂.η y ∈ Set.range M₁.η) :
    letI := M₁.yn; letI := M₁.ys; letI := M₂.yn; letI := M₂.ys
    M₁.Y ≃L[ℝ] M₂.Y :=
  letI := M₁.yn; letI := M₁.ys; letI := M₂.yn; letI := M₂.ys
  let F := targetCLM M₁ M₂ h12
  let G := targetCLM M₂ M₁ h21
  { toLinearEquiv :=
      { toLinearMap := F.toLinearMap
        invFun := G
        left_inv := fun y => η_injective M₁ (by
          change M₁.η ((h21 (h12 y).choose).choose) = M₁.η y
          rw [(h21 _).choose_spec, (h12 y).choose_spec])
        right_inv := fun y => η_injective M₂ (by
          change M₂.η ((h12 (h21 y).choose).choose) = M₂.η y
          rw [(h12 _).choose_spec, (h21 y).choose_spec]) }
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

lemma targetEquivOfRange_η (M₁ M₂ : Model a k p)
    (h12 : ∀ y : M₁.Y, M₁.η y ∈ Set.range M₂.η)
    (h21 : ∀ y : M₂.Y, M₂.η y ∈ Set.range M₁.η) (y : M₁.Y) :
    M₂.η (targetEquivOfRange M₁ M₂ h12 h21 y) = M₁.η y :=
  (h12 y).choose_spec

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ModelEquivCLE
