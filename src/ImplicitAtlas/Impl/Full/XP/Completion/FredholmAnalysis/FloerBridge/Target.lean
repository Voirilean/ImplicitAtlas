import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Component
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer

/-!
# Multiplication by the almost complex structure along the cylinder

Pardon, arXiv:1309.2370v6, C.4: a `(0,1)`-form with values in `u^*TM` is determined by its value
on `∂₀`; the value on `∂₁` is obtained by applying `J`.  This operation preserves the local
Sobolev classes (the coefficient depends on the `W^{k,2}` map `u`) and the weighted tails (far out
`J` is constant and the coefficient depends on the weighted tube coordinate of `u`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels (tail_glue tube_local)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (indices_mem)
open scoped ENNReal Topology ContDiff Manifold Matrix

/-! ### Smooth functions are Sobolev -/

theorem weak_smooth {U : Set PlaneCoord} {g : PlaneCoord → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : PlaneCoord) : chartWeakDeriv U v g (fun y => fderiv ℝ g y v) := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by exact_mod_cast le_top)
  have hdg : Continuous (fun y => fderiv ℝ g y v) :=
    (hg.continuous_fderiv (by exact_mod_cast le_top)).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn U,
    hdg.locallyIntegrable.locallyIntegrableOn U, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  have hφ1 : Differentiable ℝ φ := (hφs 1).differentiable le_rfl
  have hdφ : Continuous (fun y => fderiv ℝ φ y v) :=
    ((hφs 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hdφc : HasCompactSupport (fun y => fderiv ℝ φ y v) := hφc.fderiv_apply ℝ v
  have h1 : ∫ x in U, g x * fderiv ℝ φ x v = ∫ x, g x * fderiv ℝ φ x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h : fderiv ℝ φ x = 0 := fderiv_of_not_mem_tsupport ℝ (fun h => hx (hφU h))
    rw [h]
    simp
  have h2 : ∫ x in U, fderiv ℝ g x v * φ x = ∫ x, fderiv ℝ g x v * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hφU h)), mul_zero]
  rw [h1, h2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdg.mul hφ1.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hg.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left)
    ((hg.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    hg1 hφ1

theorem word_smooth {U : Set PlaneCoord} {g : PlaneCoord → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ w : List PlaneCoord, ∃ h : PlaneCoord → ℝ, ContDiff ℝ ∞ h ∧ chartWeakDerivWord U w g h
  | [] => ⟨g, hg, EventuallyEq.rfl⟩
  | v :: w => by
    obtain ⟨h, hh, hw⟩ := word_smooth (U := U) hg w
    exact ⟨fun y => fderiv ℝ h y v, (hh.fderiv_right (le_of_eq rfl)).clm_apply contDiff_const,
      h, hw, weak_smooth hh v⟩

theorem sob_smooth {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    {g : PlaneCoord → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) : IsChartSobolev U k 2 g := by
  choose G hG hw using fun ab : ℕ × ℕ => word_smooth (U := U) hg (chartDirectionWord ab)
  haveI : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2
      (ne_top_of_le_ne_top hUc.measure_lt_top.ne (measure_mono subset_closure))
  refine ⟨G, fun ab _ => ⟨hw ab, ?_⟩⟩
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn (hG ab).continuous.continuousOn
  exact Memℒp.of_bound (hG ab).continuous.aestronglyMeasurable C
    ((ae_restrict_iff' hU.measurableSet).2
      (Eventually.of_forall fun y hy => hC y (subset_closure hy)))

theorem sob_mono {U : Set PlaneCoord} {k m : ℕ} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => hG ab (indices_mem.mpr (le_trans (indices_mem.mp hab) h))⟩

/-! ### The almost complex structure in charts -/

section JChart

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The matrix of `J s` in the extended chart at `x0`. -/
def jChartCLM (J : ℝ → AlmostComplexStructure I M) (x0 : M) (s : ℝ) (z : E) : E →L[ℝ] E :=
  (mfderiv I 𝓘(ℝ, E) (extChartAt I x0) ((extChartAt I x0).symm z) : E →L[ℝ] E).comp
    (((J s).endo ((extChartAt I x0).symm z) : E →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x0).symm z : E →L[ℝ] E))

theorem contDiffOn_jChartCLM (J : ℝ → AlmostComplexStructure I M)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun z : ℝ × TangentBundle I M =>
        (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle I M))) (x0 : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => jChartCLM J x0 z.1 z.2)
      (univ ×ˢ (extChartAt I x0).target) := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  have hT : IsOpen (extChartAt I x0).target := isOpen_extChartAt_target x0
  have hS : IsOpen (extChartAt I x0).source := isOpen_extChartAt_source x0
  have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x0).symm (extChartAt I x0).target :=
    contMDiffOn_extChartAt_symm x0
  have h1t := h1.contMDiffOn_tangentMapWithin (m := ∞) (le_of_eq rfl) hT.uniqueMDiffOn
  have h2 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x0) (extChartAt I x0).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have h2t := h2.contMDiffOn_tangentMapWithin (m := ∞) (le_of_eq rfl) hS.uniqueMDiffOn
  have hp1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × E => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (z.2, v)) := by
    have h := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E)) (n := ⊤)
    rw [← modelWithCornersSelf_prod] at h
    exact h.comp (contMDiff_snd.prod_mk_space contMDiff_const)
  have hT1 := h1t.comp (hp1.contMDiffOn (s := univ ×ˢ (extChartAt I x0).target))
    (fun z hz => hz.2)
  have hT2 := hJ.comp_contMDiffOn ((contMDiffOn_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))).prod_mk hT1)
  have hT3 := h2t.comp hT2 (fun z hz => (extChartAt I x0).map_target hz.2)
  have h4 := contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, E)) (n := ⊤)
  rw [← modelWithCornersSelf_prod] at h4
  have hT4 := h4.comp_contMDiffOn hT3
  have hT5 := (ContinuousLinearMap.snd ℝ E E).contMDiff.comp_contMDiffOn hT4
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hT5
  refine hT5.contDiffOn.congr fun z hz => ?_
  show jChartCLM J x0 z.1 z.2 v =
    mfderivWithin I 𝓘(ℝ, E) (extChartAt I x0) (extChartAt I x0).source
      ((extChartAt I x0).symm z.2) ((J z.1).endo ((extChartAt I x0).symm z.2)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x0).symm (extChartAt I x0).target z.2 v))
  rw [mfderivWithin_of_isOpen hT hz.2,
    mfderivWithin_of_isOpen hS ((extChartAt I x0).map_target hz.2)]
  rfl

theorem mfderiv_chart_inv (x0 : M) {x : M} (hx : x ∈ (extChartAt I x0).source) (ξ : E) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x0).symm (extChartAt I x0 x) : E →L[ℝ] E)
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I x0) x : E →L[ℝ] E) ξ) = ξ := by
  have hf : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x0) x :=
    ((contMDiffOn_extChartAt (I := I) (x := x0) (n := ∞)).contMDiffAt
      ((chartAt H x0).open_source.mem_nhds (by rwa [extChartAt_source] at hx))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hg : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x0).symm (extChartAt I x0 x) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x0).contMDiffAt
      ((isOpen_extChartAt_target x0).mem_nhds ((extChartAt I x0).map_source hx))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h := mfderiv_comp x hg hf
  have he : ((extChartAt I x0).symm ∘ extChartAt I x0) =ᶠ[𝓝 x] id :=
    eventually_of_mem ((isOpen_extChartAt_source x0).mem_nhds hx)
      (fun y hy => (extChartAt I x0).left_inv hy)
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h ξ).symm

theorem jChartCLM_apply (J : ℝ → AlmostComplexStructure I M) (x0 : M) {x : M}
    (hx : x ∈ (extChartAt I x0).source) (s : ℝ) (ξ : E) :
    jChartCLM J x0 s (extChartAt I x0 x)
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x0) x : E →L[ℝ] E) ξ) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x0) x : E →L[ℝ] E)
        (((J s).endo x : E →L[ℝ] E) ξ) := by
  show (mfderiv I 𝓘(ℝ, E) (extChartAt I x0) ((extChartAt I x0).symm (extChartAt I x0 x)) :
        E →L[ℝ] E)
      (((J s).endo ((extChartAt I x0).symm (extChartAt I x0 x)) : E →L[ℝ] E)
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x0).symm (extChartAt I x0 x) : E →L[ℝ] E)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x0) x : E →L[ℝ] E) ξ))) = _
  rw [mfderiv_chart_inv x0 hx, (extChartAt I x0).left_inv hx]

end JChart

/-! ### `J ξ` along the cylinder -/

/-- The section `J ξ` of `u^*TM`. -/
def jField (X : FloerCylinderInput) (ξ : FloerAlong X) : FloerAlong X :=
  fun y => ((X.path.J (y 1)).endo (X.liftMap y) : X.target.E →L[ℝ] X.target.E) (ξ y)

theorem jField_periodic (X : FloerCylinderInput) {ξ : FloerAlong X}
    (hξ : Function.Periodic ξ (planeDir 0)) : Function.Periodic (jField X ξ) (planeDir 0) := by
  intro y
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have h2 : X.liftMap (y + planeDir 0) = X.liftMap y := by
    rw [← shift_one_eq, liftMap_shift]
  unfold jField
  rw [h1, hξ y]
  show ((X.path.J (y 1)).endo (X.liftMap (y + planeDir 0)) : X.target.E →L[ℝ] X.target.E) (ξ y) = _
  rw [h2]

theorem jField_local (x : FloerOperatorDatum) {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    (ξ : FloerAlong x.raw) (hξ : x.raw.IsLocalSobolev m ξ) :
    x.raw.IsLocalSobolev m (jField x.raw ξ) := by
  intro Q i
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  refine sob_local Q.isOpen_region Q.isCompact_closure fun z0 hz0 => ?_
  set c := extChartAt x.raw.target.I Q.base with hc
  have hsrc0 : x.raw.liftMap z0 ∈ c.source := Q.inPatch hz0
  have hV0 : IsOpen (x.raw.liftMap ⁻¹' c.source) :=
    (isOpen_extChartAt_source _).preimage (continuous_liftMap _)
  obtain ⟨r, hr, hball⟩ := exists_ball hV0 (show z0 ∈ x.raw.liftMap ⁻¹' c.source from hsrc0)
  set U := Metric.ball z0 r with hUd
  have hUcl : closure U ⊆ x.raw.liftMap ⁻¹' c.source :=
    (Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hball
  have hUc : IsCompact (closure U) :=
    (isCompact_closedBall z0 r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  set Q' : FloerPatch x.raw :=
    ⟨Q.base, Q.dim, Q.frame, U, Metric.isOpen_ball, hUc, fun y hy => hUcl hy⟩ with hQ'
  have hg : ∀ j, IsChartSobolev U m 2 (fun y => Q.expr ξ y j) := hξ Q'
  have huc : ∀ j, IsChartSobolev U m 2 (fun y => x.raw.map.coord Q.base Q.frame y j) :=
    fun j => sob_mono hmk (x.weighted.1 Q.base U Metric.isOpen_ball hUc (fun y hy => hUcl hy)
      Q.dim Q.frame j)
  set f : PlaneCoord → Fin (Q.dim + 1) → ℝ :=
    fun y => Fin.cons (y 1) (x.raw.map.coord Q.base Q.frame y) with hfd
  have hf : ∀ j, IsChartSobolev U m 2 (fun y => f y j) := by
    refine Fin.cases ?_ (fun j => ?_)
    · have e : (fun y => f y 0) = fun y : PlaneCoord => y 1 := by
        funext y
        simp only [hfd, Fin.cons_zero]
      rw [e]
      exact sob_smooth Metric.isOpen_ball hUc
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff m
    · have e : (fun y => f y j.succ) = fun y => x.raw.map.coord Q.base Q.frame y j := by
        funext y
        simp only [hfd, Fin.cons_succ]
      rw [e]
      exact huc j
  set Φ : ℝ × (Fin (Q.dim + 1) → ℝ) → (Fin Q.dim → ℝ) →L[ℝ] (Fin Q.dim → ℝ) := fun p =>
    (Q.frame : x.raw.target.E →L[ℝ] (Fin Q.dim → ℝ)).comp
      ((jChartCLM x.raw.path.J Q.base (p.2 0) (Q.frame.symm (Fin.tail p.2))).comp
        (Q.frame.symm : (Fin Q.dim → ℝ) →L[ℝ] x.raw.target.E)) with hΦd
  set W : Set (ℝ × (Fin (Q.dim + 1) → ℝ)) := {p | Q.frame.symm (Fin.tail p.2) ∈ c.target}
    with hWd
  have htl : ContDiff ℝ ∞ (fun p : ℝ × (Fin (Q.dim + 1) → ℝ) => Q.frame.symm (Fin.tail p.2)) :=
    Q.frame.symm.contDiff.comp
      (contDiff_pi.2 fun j => (contDiff_apply ℝ ℝ j.succ).comp contDiff_snd)
  have hW : IsOpen W := (isOpen_extChartAt_target _).preimage htl.continuous
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × (Fin (Q.dim + 1) → ℝ) =>
        (p.2 0, Q.frame.symm (Fin.tail p.2))) :=
      ((contDiff_apply ℝ ℝ (0 : Fin (Q.dim + 1))).comp contDiff_snd).prod htl
    have hj : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin (Q.dim + 1) → ℝ) =>
        jChartCLM x.raw.path.J Q.base (p.2 0) (Q.frame.symm (Fin.tail p.2))) W :=
      (contDiffOn_jChartCLM _ x.raw.path.smoothJ Q.base).comp hmap.contDiffOn
        (fun p hp => ⟨mem_univ _, hp⟩)
    exact contDiffOn_const.clm_comp (hj.clm_comp contDiffOn_const)
  have hcball : Metric.closedBall z0 r ⊆ x.raw.liftMap ⁻¹' c.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have hucc : ContinuousOn (fun y => x.raw.map.coord Q.base Q.frame y)
      (x.raw.liftMap ⁻¹' c.source) :=
    Q.frame.continuous.comp_continuousOn
      ((continuousOn_extChartAt _).comp (continuous_liftMap _).continuousOn (fun y hy => hy))
  have hfc : ContinuousOn f (x.raw.liftMap ⁻¹' c.source) := by
    refine continuousOn_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp only [hfd, Fin.cons_zero]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn
    · simp only [hfd, Fin.cons_succ]
      exact (continuous_apply j).comp_continuousOn hucc
  set K : Set (ℝ × (Fin (Q.dim + 1) → ℝ)) := (fun y => (y 0, f y)) '' Metric.closedBall z0 r
    with hKd
  have hK : IsCompact K :=
    (isCompact_closedBall z0 r).image_of_continuousOn
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn).prod
        (hfc.mono hcball))
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    show Q.frame.symm (Fin.tail (f y)) ∈ c.target
    have e : Fin.tail (f y) = x.raw.map.coord Q.base Q.frame y := by
      simp only [hfd, Fin.tail_cons]
    rw [e]
    have e2 : Q.frame.symm (x.raw.map.coord Q.base Q.frame y) = c (x.raw.liftMap y) :=
      Q.frame.symm_apply_apply _
    rw [e2]
    exact c.map_source (hcball hy)
  have hVU : IsChartRelCompact (Metric.ball z0 (r / 4)) U :=
    relCompact_ball (by linarith) (Metric.closedBall_subset_ball (by linarith))
  have hR : (∑ j, chartSobolevENorm U m 2 (fun y => f y j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => by
      exact (chartCalculus.1 U Metric.isOpen_ball m 2 two_exponent _ _ (ae_eq_refl _) (hf j)).2.1
  obtain ⟨C, -, hmul⟩ := Multiplier.linearMultiplier (Q.dim + 1) Q.dim Q.dim m hm U
    (Metric.ball z0 (r / 4)) Metric.isOpen_ball Metric.isOpen_ball hVU W K hW hK hKW Φ hΦ _ hR
  have h := (hmul f (Q.expr ξ) (hfc.mono (subset_closure.trans hUcl))
    (fun y hy => ⟨y, Metric.ball_subset_closedBall hy, rfl⟩) le_rfl hg).1 i
  refine ⟨Metric.ball z0 (r / 4), Metric.isOpen_ball, Metric.mem_ball_self (by linarith), _, h, ?_⟩
  refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter
    Q.isOpen_region.measurableSet)).2 (Eventually.of_forall fun y hy => ?_)
  have hyU : y ∈ U := Metric.ball_subset_ball (by linarith) hy.1
  have hys : x.raw.liftMap y ∈ c.source := hUcl (subset_closure hyU)
  show Q.expr (jField x.raw ξ) y i = Φ (y 0, f y) (Q.expr ξ y) i
  have e1 : (f y) 0 = y 1 := by simp only [hfd, Fin.cons_zero]
  have e2 : Q.frame.symm (Fin.tail (f y)) = c (x.raw.liftMap y) := by
    have e : Fin.tail (f y) = x.raw.map.coord Q.base Q.frame y := by
      simp only [hfd, Fin.tail_cons]
    rw [e]
    exact Q.frame.symm_apply_apply _
  have e3 : Q.frame.symm (Q.expr ξ y) =
      (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) c (x.raw.liftMap y) :
        x.raw.target.E →L[ℝ] x.raw.target.E) (ξ y) :=
    Q.frame.symm_apply_apply _
  have e4 : Φ (y 0, f y) (Q.expr ξ y) = Q.frame (jChartCLM x.raw.path.J Q.base (f y 0)
      (Q.frame.symm (Fin.tail (f y))) (Q.frame.symm (Q.expr ξ y))) := rfl
  rw [e4, e1, e2, e3, jChartCLM_apply _ _ hys]
  rfl

/-- Far along an end `J` is constant, so `J ξ` keeps the weighted tails. -/
theorem jField_tail (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) {m : ℕ} (hm : 4 ≤ m)
    (hmk : m ≤ x.raw.k) (hJp : ∀ s, c.cut ≤ s → x.raw.path.J s = x.raw.path.plus)
    (hJm : ∀ s, s ≤ -c.cut → x.raw.path.J s = x.raw.path.minus)
    (hin : ∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
      x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime))
    (ξ : FloerAlong x.raw) (hξp : Function.Periodic ξ (planeDir 0))
    (hξ : x.raw.IsLocalSobolev m ξ) (b : Bool)
    (htail : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) :
    IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) (jField x.raw ξ)) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  set A := c.tube b with hA
  set Jb := if b then x.raw.path.plus else x.raw.path.minus with hJbd
  set sb : ℝ := if b then c.cut else -c.cut with hsbd
  have hJsb : x.raw.path.J sb = Jb := by
    cases b
    · simp only [hsbd, hJbd, Bool.false_eq_true, if_false]
      exact hJm _ le_rfl
    · simp only [hsbd, hJbd, if_true]
      exact hJp _ le_rfl
  have hJy : ∀ y ∈ endStrip c.cut, x.raw.path.J ((reflectAt b y) 1) = Jb := by
    intro y hy
    have hy' : c.cut < y 1 := hy
    rw [reflectAt_apply_one]
    cases b
    · simp only [hJbd, Bool.false_eq_true, if_false]
      exact hJm _ (by linarith)
    · simp only [hJbd, if_true]
      exact hJp _ hy'.le
  set F := Fin A.n → ℝ with hF
  set D : Set (ℝ × F) := {p | p.2 ∈ A.dom (p.1 : FloerTime)} with hD
  have hDo : IsOpen D := A.openDom
  set Φ : ℝ × F → F →L[ℝ] F := fun p =>
    (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log (p.1 : FloerTime)) (A.exp (p.1 : FloerTime) p.2) :
        x.raw.target.E →L[ℝ] F).comp
      (((Jb.endo (A.exp (p.1 : FloerTime) p.2)) : x.raw.target.E →L[ℝ] x.raw.target.E).comp
        (mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 :
          F →L[ℝ] x.raw.target.E)) with hΦd
  have himg : ∀ t : FloerTime, IsOpen (A.image t) := by
    intro t
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact A.openImage.preimage (continuous_const.prod_mk continuous_id :
      Continuous (fun z : x.raw.target.M => (r, z)))
  have hdom : ∀ t : FloerTime, IsOpen (A.dom t) := by
    intro t
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact A.openDom.preimage (continuous_const.prod_mk continuous_id :
      Continuous (fun v : F => (r, v)))
  have hexpd : ∀ p ∈ D, MDifferentiableAt 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 := by
    intro p hp
    have h : ContMDiffOn 𝓘(ℝ, F) x.raw.target.I ∞ (A.exp (p.1 : FloerTime))
        (A.dom (p.1 : FloerTime)) :=
      A.smoothExp.comp ((contMDiff_const.prod_mk contMDiff_id).contMDiffOn
        (s := A.dom (p.1 : FloerTime)) : ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞
          (fun v => (p.1, v)) _) (fun v hv => hv)
    exact (h.contMDiffAt ((hdom _).mem_nhds hp)).mdifferentiableAt (by exact_mod_cast le_top)
  have hlogd : ∀ (t : FloerTime) (q : x.raw.target.M), q ∈ A.image t →
      MDifferentiableAt x.raw.target.I 𝓘(ℝ, F) (A.log t) q := by
    intro t q hq
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h : ContMDiffOn x.raw.target.I 𝓘(ℝ, F) ∞ (A.log (r : FloerTime))
        (A.image (r : FloerTime)) :=
      A.smoothLog.comp ((contMDiff_const.prod_mk contMDiff_id).contMDiffOn
        (s := A.image (r : FloerTime)) : ContMDiffOn x.raw.target.I (𝓘(ℝ, ℝ).prod x.raw.target.I) ∞
          (fun z => (r, z)) _) (fun z hz => hz)
    exact (h.contMDiffAt ((himg _).mem_nhds hq)).mdifferentiableAt (by exact_mod_cast le_top)
  have hΦ : ContDiffOn ℝ ∞ Φ D := by
    refine contDiffOn_of_locally_contDiffOn fun p0 hp0 => ?_
    set q0 := A.exp (p0.1 : FloerTime) p0.2 with hq0
    set c0 := extChartAt x.raw.target.I q0 with hc0
    set u := D ∩ (fun p : ℝ × F => A.exp (p.1 : FloerTime) p.2) ⁻¹' c0.source with hu
    have hexpc : ContinuousOn (fun p : ℝ × F => A.exp (p.1 : FloerTime) p.2) D :=
      A.smoothExp.continuousOn
    have huo : IsOpen u := hexpc.isOpen_inter_preimage hDo (isOpen_extChartAt_source _)
    have hp0u : p0 ∈ u := ⟨hp0, mem_extChartAt_source (I := x.raw.target.I) _⟩
    refine ⟨u, huo, hp0u, ?_⟩
    have hsrc_e : ContMDiffOn x.raw.target.I 𝓘(ℝ, x.raw.target.E) ∞ c0 c0.source := by
      rw [hc0, extChartAt_source]
      exact contMDiffOn_extChartAt
    have he : ContDiffOn ℝ ∞ (fun p : ℝ × F => c0 (A.exp (p.1 : FloerTime) p.2)) u := by
      have h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, x.raw.target.E) ∞
          (fun p : ℝ × F => c0 (A.exp (p.1 : FloerTime) p.2)) u :=
        hsrc_e.comp (A.smoothExp.mono inter_subset_left) (fun p hp => hp.2)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiffOn
    set L : Set (ℝ × x.raw.target.E) := {z | z.2 ∈ c0.target ∧
      c0.symm z.2 ∈ A.image (z.1 : FloerTime)} with hL
    have hLo : IsOpen L := by
      have h1 : ContinuousOn (fun z : ℝ × x.raw.target.E => (z.1, c0.symm z.2))
          (univ ×ˢ c0.target) :=
        continuousOn_fst.prod ((continuousOn_extChartAt_symm _).comp continuousOn_snd
          (fun z hz => hz.2))
      have h2 := h1.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target _))
        A.openImage
      have e : L = univ ×ˢ c0.target ∩ (fun z : ℝ × x.raw.target.E => (z.1, c0.symm z.2)) ⁻¹'
          {z : ℝ × x.raw.target.M | z.2 ∈ A.image (z.1 : FloerTime)} := by
        ext z
        simp [hL]
      rw [e]
      exact h2
    have hlam : ContDiffOn ℝ ∞ (fun z : ℝ × x.raw.target.E =>
        A.log (z.1 : FloerTime) (c0.symm z.2)) L := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, x.raw.target.E)) (𝓘(ℝ, ℝ).prod x.raw.target.I) ∞
          (fun z : ℝ × x.raw.target.E => (z.1, c0.symm z.2)) L :=
        (contMDiffOn_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, x.raw.target.E))).prod_mk
          ((contMDiffOn_extChartAt_symm q0).comp
            (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, x.raw.target.E))) (fun z hz => hz.1))
      have h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, x.raw.target.E)) 𝓘(ℝ, F) ∞
          (fun z : ℝ × x.raw.target.E => A.log (z.1 : FloerTime) (c0.symm z.2)) L :=
        A.smoothLog.comp h1 (fun z hz => hz.2)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiffOn
    have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    set Dlam : ℝ × x.raw.target.E → x.raw.target.E →L[ℝ] F := fun z =>
      fderiv ℝ (fun w => A.log (z.1 : FloerTime) (c0.symm w)) z.2 with hDlam
    have hDl : ContDiffOn ℝ ∞ Dlam L := by
      refine ((hlam.fderiv_of_isOpen hLo (le_of_eq rfl)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ x.raw.target.E))).congr ?_
      intro z hz
      exact ((((hlam.contDiffAt (hLo.mem_nhds hz)).differentiableAt hone).hasFDerivAt).comp z.2
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)).fderiv
    set De : ℝ × F → F →L[ℝ] x.raw.target.E := fun p =>
      fderiv ℝ (fun w => c0 (A.exp (p.1 : FloerTime) w)) p.2 with hDe
    have hDes : ContDiffOn ℝ ∞ De u := by
      refine ((he.fderiv_of_isOpen huo (le_of_eq rfl)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ F))).congr ?_
      intro p hp
      exact ((((he.contDiffAt (huo.mem_nhds hp)).differentiableAt hone).hasFDerivAt).comp p.2
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    have hmapL : ∀ p ∈ u, (p.1, c0 (A.exp (p.1 : FloerTime) p.2)) ∈ L := by
      intro p hp
      refine ⟨c0.map_source hp.2, ?_⟩
      show c0.symm (c0 (A.exp (p.1 : FloerTime) p.2)) ∈ A.image (p.1 : FloerTime)
      rw [c0.left_inv hp.2]
      exact (A.log_exp _ _ hp.1).1
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × F => Dlam (p.1, c0 (A.exp (p.1 : FloerTime) p.2))) u :=
      hDl.comp (contDiffOn_fst.prod he) hmapL
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × F =>
        jChartCLM x.raw.path.J q0 sb (c0 (A.exp (p.1 : FloerTime) p.2))) u :=
      (contDiffOn_jChartCLM _ x.raw.path.smoothJ q0).comp
        (f := fun p : ℝ × F => (sb, c0 (A.exp (p.1 : FloerTime) p.2)))
        (contDiffOn_const.prod he) (fun p hp => ⟨mem_univ _, c0.map_source hp.2⟩)
    refine ((h1.clm_comp (h2.clm_comp hDes)).mono inter_subset_right).congr fun p hp => ?_
    have hpu : p ∈ u := hp.2
    set q := A.exp (p.1 : FloerTime) p.2 with hq
    have hqs : q ∈ c0.source := hpu.2
    have hqim : q ∈ A.image (p.1 : FloerTime) := (A.log_exp _ _ hpu.1).1
    have hmfc : MDifferentiableAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) c0 q :=
      (hsrc_e.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hqs)).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hlam_d : DifferentiableAt ℝ (fun w => A.log (p.1 : FloerTime) (c0.symm w)) (c0 q) := by
      have h := (hlam.contDiffAt (hLo.mem_nhds (hmapL p hpu))).differentiableAt hone
      exact h.comp (c0 q) ((differentiableAt_const p.1).prod differentiableAt_id)
    have hc1 : (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log (p.1 : FloerTime)) q :
          x.raw.target.E →L[ℝ] F) =
        (Dlam (p.1, c0 q)).comp (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) c0 q :
          x.raw.target.E →L[ℝ] x.raw.target.E) := by
      have heq : A.log (p.1 : FloerTime) =ᶠ[𝓝 q]
          (fun w => A.log (p.1 : FloerTime) (c0.symm w)) ∘ c0 :=
        eventually_of_mem ((isOpen_extChartAt_source _).mem_nhds hqs) (fun z hz => by
          show _ = A.log (p.1 : FloerTime) (c0.symm (c0 z))
          rw [c0.left_inv hz])
      rw [heq.mfderiv_eq, mfderiv_comp q hlam_d.mdifferentiableAt hmfc, mfderiv_eq_fderiv]
    have hc2 : De p = (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) c0 q :
          x.raw.target.E →L[ℝ] x.raw.target.E).comp
        (mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 :
          F →L[ℝ] x.raw.target.E) := by
      have h := mfderiv_comp p.2 hmfc (hexpd p hpu.1)
      rw [mfderiv_eq_fderiv] at h
      exact h
    refine ContinuousLinearMap.ext fun v => ?_
    show (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log (p.1 : FloerTime)) q :
          x.raw.target.E →L[ℝ] F)
        ((Jb.endo q : x.raw.target.E →L[ℝ] x.raw.target.E)
          ((mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 :
            F →L[ℝ] x.raw.target.E) v)) =
      Dlam (p.1, c0 q) (jChartCLM x.raw.path.J q0 sb (c0 q) (De p v))
    rw [hc1, hc2]
    show Dlam (p.1, c0 q) ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) c0 q :
          x.raw.target.E →L[ℝ] x.raw.target.E)
          ((Jb.endo q : x.raw.target.E →L[ℝ] x.raw.target.E)
            ((mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 :
              F →L[ℝ] x.raw.target.E) v))) =
      Dlam (p.1, c0 q) (jChartCLM x.raw.path.J q0 sb (c0 q)
        ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) c0 q :
          x.raw.target.E →L[ℝ] x.raw.target.E)
          ((mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp (p.1 : FloerTime)) p.2 :
            F →L[ℝ] x.raw.target.E) v)))
    rw [jChartCLM_apply _ _ hqs, hJsb]
  have hlogper : ∀ y : PlaneCoord, x.raw.map.logAt b A (y + planeDir 0) =
      x.raw.map.logAt b A y := by
    intro y
    have h1 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have h2 : ((y 0 + 1 : ℝ) : FloerTime) = (y 0 : FloerTime) := AddCircle.coe_add_period 1 (y 0)
    have h3 : x.raw.map.outward b (y + planeDir 0) = x.raw.map.outward b y :=
      Tube.outward_periodic x.raw.map b y
    unfold FloerCylinderMap.logAt
    rw [h1, h2, h3]
  have hper : Function.Periodic (fun y => Φ (y 0, x.raw.map.logAt b A y)) (planeDir 0) := by
    intro y
    have h1 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have h2 : ((y 0 + 1 : ℝ) : FloerTime) = (y 0 : FloerTime) := AddCircle.coe_add_period 1 (y 0)
    show Φ ((y + planeDir 0) 0, x.raw.map.logAt b A (y + planeDir 0)) =
      Φ (y 0, x.raw.map.logAt b A y)
    rw [hlogper, h1]
    simp only [hΦd]
    rw [h2]
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : F)} ⊆ D := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact A.zero _
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hDo hW0
  set K : Set (ℝ × F) := Icc (-1 : ℝ) 2 ×ˢ Metric.closedBall 0 ρ with hKd
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKD : K ⊆ D := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine hthick (Metric.mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using mem_closedBall_zero_iff.1 hv)
  obtain ⟨R1, -, -, -, hR1, -, -, -, -, -, htailh, hhc, -, -, -⟩ :=
    Bound.farGeometry x c c m hm hmk b
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (Tube.logAt_small x.raw b A hρ)
  set R := max (max R1 R0) c.cut with hRd
  have hcR : c.cut ≤ R := le_max_right _ _
  have hR1R : R1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR0R : R0 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hhc' : ContinuousOn (x.raw.map.logAt b A) (endStrip R) :=
    hhc.mono (fun y hy => show R1 < y 1 from lt_of_le_of_lt hR1R hy)
  have hhK : ∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, x.raw.map.logAt b A y) ∈ K := by
    intro y hy h1 h2
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (hR0 R hR0R y (le_of_lt hy)).le
  have hδ : 0 ≤ x.raw.δ := x.raw.small.2.1.le
  obtain ⟨C, -, hmul⟩ := Bound.farWeightedMultiplier A.n A.n A.n m hm x.raw.δ c.cut R hδ
    c.zero_le_cut hcR (x.raw.map.logAt b A) D K hDo hKc hKD Φ hΦ htailh hhc' hhK hper
  set g := x.raw.tubeExpr b A ξ with hgd
  set q := x.raw.tubeExpr b A (jField x.raw ξ) with hqd
  have heq : ∀ y ∈ endStrip R, q y = Φ (y 0, x.raw.map.logAt b A y) (g y) := by
    intro y hy
    have hyc : y ∈ endStrip c.cut := show c.cut < y 1 from lt_of_le_of_lt hcR hy
    set p := x.raw.map.outward b y with hp
    set t : FloerTime := (y 0 : FloerTime) with ht
    have hpim : p ∈ A.image t := c.inTube b y (le_of_lt hyc)
    set w := x.raw.map.logAt b A y with hw
    have hwlog : w = A.log t p := rfl
    have hwd : w ∈ A.dom t := (A.exp_log t p hpim).1
    have hexpw : A.exp t w = p := (A.exp_log t p hpim).2
    have hJref : (jField x.raw ξ) (reflectAt b y) =
        (Jb.endo p : x.raw.target.E →L[ℝ] x.raw.target.E) (ξ (reflectAt b y)) := by
      unfold jField
      rw [hJy y hyc, liftMap_reflect]
    have hinv : ∀ v : x.raw.target.E,
        (mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp t) w : F →L[ℝ] x.raw.target.E)
          ((mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log t) p : x.raw.target.E →L[ℝ] F) v) = v := by
      intro v
      have hlp := hlogd t p hpim
      have hep : MDifferentiableAt 𝓘(ℝ, F) x.raw.target.I (A.exp t) (A.log t p) :=
        hexpd (y 0, w) hwd
      have h := mfderiv_comp p hep hlp
      have he : (A.exp t ∘ A.log t) =ᶠ[𝓝 p] id :=
        eventually_of_mem ((himg t).mem_nhds hpim) (fun z hz => (A.exp_log t z hz).2)
      rw [he.mfderiv_eq, mfderiv_id] at h
      exact (DFunLike.congr_fun h v).symm
    show q y = Φ (y 0, w) (g y)
    have hq1 : q y = (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log t) p : x.raw.target.E →L[ℝ] F)
        ((jField x.raw ξ) (reflectAt b y)) := rfl
    have hg1 : g y = (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log t) p : x.raw.target.E →L[ℝ] F)
        (ξ (reflectAt b y)) := rfl
    have hΦ1 : Φ (y 0, w) (g y) =
        (mfderiv x.raw.target.I 𝓘(ℝ, F) (A.log t) (A.exp t w) : x.raw.target.E →L[ℝ] F)
          ((Jb.endo (A.exp t w) : x.raw.target.E →L[ℝ] x.raw.target.E)
            ((mfderiv 𝓘(ℝ, F) x.raw.target.I (A.exp t) w : F →L[ℝ] x.raw.target.E) (g y))) := rfl
    rw [hq1, hJref, hΦ1, hg1, hinv, hexpw]
  have hfar := (hmul g q htail heq).1
  have hqper : Function.Periodic q (planeDir 0) :=
    tubeExpr_periodic b A (jField_periodic x.raw hξp)
  refine tail_glue hδ (M' := c.cut - 1 / 2) (by linarith) q hqper (fun z hz => ?_) hfar
    (by linarith)
  exact tube_local hm hmk b A (c.cut - 1 / 2) (hin b) (jField x.raw ξ)
    (jField_local x hm hmk ξ hξ) z hz

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
