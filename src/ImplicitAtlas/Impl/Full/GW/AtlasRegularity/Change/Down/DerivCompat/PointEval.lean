import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main

/-!
# Continuous point evaluation on the Sobolev codomain `M.Y`

For any vertical Sobolev model `M : Model a k p` (which satisfies `evaluationOrder k 1 p`, hence
`(k - 1) * p > 2`), the interior Sobolev estimate bounds point values of `M.H.target (M.η y)`
by `‖y‖`. Consequently, evaluating `M.η y z w` at any fixed `(z, w)` is a continuous linear map
`M.Y →L[ℝ] V`, and differentiating `f.F` along `t ↦ (t • u, f.center.2 + t • e)` at `t = 0`
recovers `M.η (fderiv ℝ f.F f.center (u, e)) z w` as the derivative of `t ↦ raw ... z w`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

section PointEval

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

private lemma pointwise_pred_zero (M : Model a k p) :
    EL.ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p) := by
  have h1 : 1 < p := M.order.1
  have h2 : 2 < ((k : ℝ) - 1) * p := by simpa using M.order.2
  have hk1 : 1 ≤ k := by
    by_contra hk
    push_neg at hk
    have hk0 : k = 0 := by omega
    subst hk0
    push_cast at h2
    nlinarith
  unfold EL.ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)]
  rw [Nat.cast_sub hk1]
  simpa using h2

private lemma norm_target_component_le (M : Model a k p) (y : M.Y) (l : Fin 2)
    (i : Fin M.H.count) (j : Fin M.H.dim) :
    EL.chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η y) l i j) ≤ ‖y‖ := by
  rw [M.tnorm y]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun l' => M.H.norm (k - 1) p (M.H.target (M.η y) l'))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (Finset.mem_univ l))
  unfold Cover.norm
  refine le_trans (Finset.single_le_sum
    (f := fun j' => EL.chartSobolevNorm (M.H.core i) (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η y) l i j'))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum
    (f := fun i' => ∑ j', EL.chartSobolevNorm (M.H.core i') (k - 1) (ENNReal.ofReal p)
      (M.H.target (M.η y) l i' j'))
    (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

private lemma target_eval_bound (M : Model a k p) (l : Fin 2)
    (i : Fin M.H.count) (j : Fin M.H.dim) {y₀ : EL.PlaneCoord} (hy₀ : y₀ ∈ M.H.core i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : M.Y, ‖M.H.target (M.η y) l i j y₀‖ ≤ C * ‖y‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (M.H.isOpen i) y₀ hy₀
  have hcb : closedBall y₀ (r / 2) ⊆ M.H.core i := fun x hx =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr))
  have hrel : EL.IsChartRelCompact (ball y₀ (r / 2)) (M.H.core i) :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      (closure_ball_subset_closedBall),
      closure_ball_subset_closedBall.trans hcb⟩
  obtain ⟨C, hC, hest⟩ := interiorChartEstimate (M.H.core i) (M.H.isOpen i) (k - 1) 0
    (ENNReal.ofReal p) (Coords.sobolevExponent M) (pointwise_pred_zero M)
    (ball y₀ (r / 2)) isOpen_ball hrel
  refine ⟨C, hC.le, fun y => ?_⟩
  have hy_mem := ((M.target (M.η y)).1 ⟨y, rfl⟩).2 l i j
  have h0 := (hest _ hy_mem.1 (contDiffOn_zero.mpr hy_mem.2) y₀
    (subset_closure (Metric.mem_ball_self (half_pos hr)))).1
  exact h0.trans (mul_le_mul_of_nonneg_left (norm_target_component_le M y l i j) hC.le)

/-- Point evaluation `y ↦ M.η y z w` is a continuous linear map `M.Y →L[ℝ] V`. -/
def evalYCLM (M : Model a k p) (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    M.Y →L[ℝ] V := by
  letI := J.ac.manifold
  let evalLin : M.Y →ₗ[ℝ] V :=
    { toFun := fun y => (M.η y z w : V)
      map_add' := fun y₁ y₂ => by simp [map_add]
      map_smul' := fun c y => by simp [map_smul] }
  have hcov := M.H.covers z
  let i : Fin M.H.count := hcov.choose
  have hzs : z ∈ (M.H.coord i).source := hcov.choose_spec.1
  have hy₀ : M.H.coord i z ∈ M.H.core i := hcov.choose_spec.2
  let y₀ : EL.PlaneCoord := M.H.coord i z
  have hsymm_y₀ : (M.H.coord i).symm y₀ = z := (M.H.coord i).left_inv hzs
  have hy₀_tgt : y₀ ∈ (M.H.coord i).target := (M.H.coord i).map_source hzs
  let w_coord : EL.PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) (M.H.coord i) z w
  have hw_decomp : w =
      ∑ l : Fin 2, w_coord l •
        mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ (EL.planeDir l) := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, EL.PlaneCoord)) (I'' := 𝓘(ℝ, ℂ)) z
      (((M.H.inv i).mdifferentiableOn (by simp) y₀ hy₀_tgt).mdifferentiableAt
        ((M.H.coord i).open_target.mem_nhds hy₀_tgt))
      (((M.H.smooth i).mdifferentiableOn (by simp) z hzs).mdifferentiableAt
        ((M.H.coord i).open_source.mem_nhds hzs))
    have hid : ((M.H.coord i).symm ∘ M.H.coord i) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((M.H.coord i).open_source.mem_nhds hzs)
        (fun q hq => (M.H.coord i).left_inv hq)
    have hmf_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((M.H.coord i).symm ∘ M.H.coord i) z =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      rw [hid.mfderiv_eq, mfderiv_id]
    have hw_eq : mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ w_coord = w := by
      have h1 := congrArg (fun L => L w) (hcomp.symm.trans hmf_id)
      simpa [w_coord, y₀] using h1
    have hbasis : w_coord = ∑ l : Fin 2, w_coord l • EL.planeDir l := by
      ext m
      fin_cases m <;> simp [EL.planeDir, Fin.sum_univ_two, EuclideanSpace.single_apply]
    conv_lhs => rw [← hw_eq, hbasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
  let x : X := a.u (a.domain.curve.ν z)
  have hx_src : x ∈ (chartAt V (M.H.center i)).source := by
    have h := M.H.fits i y₀ (subset_closure hy₀)
    rwa [hsymm_y₀] at h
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
  have hbound : ∀ l : Fin 2, ∀ j : Fin M.H.dim,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : M.Y, ‖M.H.target (M.η y) l i j y₀‖ ≤ C * ‖y‖ :=
    fun l j => target_eval_bound M l i j hy₀
  choose C hC_nonneg hC_le using hbound
  let C_tot : ℝ :=
    ∑ l : Fin 2, ‖w_coord l‖ * (‖chartInv‖ * (‖(M.H.frame.symm : (Fin M.H.dim → ℝ) →L[ℝ] V)‖ *
      (∑ j : Fin M.H.dim, C l j)))
  refine LinearMap.mkContinuous evalLin C_tot fun y => ?_
  have hform := ((M.target (M.η y)).1 ⟨y, rfl⟩).1 z
  obtain ⟨L, hL⟩ := hform.1
  have heval_eq : evalLin y =
      ∑ l : Fin 2, w_coord l •
        (M.η y z (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ (EL.planeDir l)) : V) := by
    change (M.η y z w : V) = _
    rw [hL, hw_decomp, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
  rw [heval_eq]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let vec : Fin M.H.dim → ℝ := fun j => M.H.target (M.η y) l i j y₀
  have hrec : (M.η y z
      (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ (EL.planeDir l)) : V) =
      chartInv (M.H.frame.symm vec) := by
    have hvec : M.H.frame.symm vec =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
          (M.η y z (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ (EL.planeDir l))) := by
      apply M.H.frame.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      funext j
      change M.H.target (M.η y) l i j y₀ = _
      unfold Cover.target Cover.components
      dsimp only
      rw [hsymm_y₀]
    rw [hvec, hchart_cancel]
  rw [hrec]
  refine (chartInv.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((M.H.frame.symm : (Fin M.H.dim → ℝ) →L[ℝ] V).le_opNorm vec).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hC_nonneg l j)
    (norm_nonneg y))]
  intro j
  refine (hC_le l j y).trans ?_
  rw [Finset.sum_mul]
  exact Finset.single_le_sum (f := fun j' => C l j' * ‖y‖)
    (fun j' _ => mul_nonneg (hC_nonneg l j') (norm_nonneg y)) (Finset.mem_univ j)

@[simp] lemma evalYCLM_apply (M : Model a k p) (z : a.domain.curve.N)
    (w : TangentSpace 𝓘(ℝ, ℂ) z) (y : M.Y) :
    evalYCLM M z w y = (M.η y z w : V) := rfl

/-- Along the ray `t ↦ (t • u, f.center.2 + t • e)`, the pointwise raw residual is differentiable
at `t = 0` with derivative `M.η (fderiv ℝ f.F f.center (u, e)) z w`. -/
theorem hasDerivAt_raw_of_chart {M : Model a k p} (f : Chart M) (u : M.U) (e : M.E)
    (z : a.domain.curve.N) (w : TangentSpace 𝓘(ℝ, ℂ) z) :
    HasDerivAt (fun t : ℝ => (raw f.toCoordinates f.φ (t • u, f.center.2 + t • e) z w : V))
      (M.η (fderiv ℝ f.F f.center (u, e)) z w : V) 0 := by
  let γ : ℝ → M.U × M.E := fun t => (t • u, f.center.2 + t • e)
  have hγ0 : γ 0 = f.center := by
    simp [γ, Chart.center]
  have hγ_deriv : HasDerivAt γ (u, e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have h2 : HasDerivAt (fun t : ℝ => f.center.2 + t • e) e 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) f.center.2).add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    exact h1.prod h2
  have hF_diff : DifferentiableAt ℝ f.F f.center := by
    have hopen : IsOpen (f.radius ×ˢ (Set.univ : Set M.E)) := f.isOpen.prod isOpen_univ
    have hmem : f.center ∈ f.radius ×ˢ (Set.univ : Set M.E) := ⟨f.zero_mem, Set.mem_univ _⟩
    exact (f.differentiable.differentiableOn (by simp) f.center hmem).differentiableAt
      (hopen.mem_nhds hmem)
  have hF_at : HasFDerivAt f.F (fderiv ℝ f.F f.center) (γ 0) := by
    rw [hγ0]
    exact hF_diff.hasFDerivAt
  have hFγ : HasDerivAt (fun t : ℝ => f.F (γ t)) (fderiv ℝ f.F f.center (u, e)) 0 :=
    hF_at.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have heval : HasDerivAt (fun t : ℝ => evalYCLM M z w (f.F (γ t)))
      (evalYCLM M z w (fderiv ℝ f.F f.center (u, e))) 0 :=
    (evalYCLM M z w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
  have hev : (fun t : ℝ => (raw f.toCoordinates f.φ (γ t) z w : V)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => evalYCLM M z w (f.F (γ t))) := by
    have hcont : ContinuousAt (fun t : ℝ => t • u) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hmem : (fun t : ℝ => t • u) 0 ∈ f.radius := by simpa using f.zero_mem
    filter_upwards [hcont.preimage_mem_nhds (f.isOpen.mem_nhds hmem)] with t ht
    change (raw f.toCoordinates f.φ (γ t) z w : V) = (M.η (f.F (γ t)) z w : V)
    rw [f.equation (γ t) ht]
  exact heval.congr_of_eventuallyEq hev

end PointEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
