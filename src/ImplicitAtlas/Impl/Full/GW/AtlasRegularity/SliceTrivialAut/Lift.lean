import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalProduct
import ImplicitAtlas.Specs.Full.GW.GromovAnalysis

/-!
# Fibre coordinates on the normalizations of nearby fibres

A product chart at a smooth point of a fibre of a holomorphic curve family gives, on every
nearby fibre, a holomorphic local coordinate of the normalizing surface.  A map of that
surface which satisfies the Cauchy–Riemann equations is then a `J`-holomorphic disc in the
coordinate, and its derivative has the same image.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Lift

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
  (exists_analytic_chart)

variable {g n : ℕ}

/-- A holomorphic local section of the projection through `y` makes `y` a smooth point. -/
theorem mem_smoothLocus_of_section (F : CurveFamilyData g n) {y : F.T} {σ : F.B → F.T} {s : F.B}
    (hσ : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ s) (hy : σ s = y)
    (hr : ∀ᶠ t in 𝓝 s, F.F.proj (σ t) = t) :
    y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (σ s) :=
    (F.hol (σ s)).mdifferentiableAt le_top
  have hc := mfderiv_comp s hp hσ
  have hid : (F.F.proj ∘ σ) =ᶠ[𝓝 s] id := hr
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  subst hy
  intro u
  let u' : BaseModel g n := u
  let v : TotalModel g n := mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ s u'
  refine ⟨v, ?_⟩
  exact (mfderiv_real_apply' hp v).trans (DFunLike.congr_fun hc u').symm

/-- A continuous family of smooth points of one fibre lifts continuously to the normalization. -/
theorem exists_continuous_lift (F : CurveFamilyData g n) (s : F.B) (c : ℂ → F.T) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn c U) (hf : ∀ w ∈ U, F.F.proj (c w) = s)
    (hs : ∀ w ∈ U, c w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ h : ℂ → (F.geom.norm s).surface.carrier,
      (∀ w ∈ U, ((F.geom.norm s).ν (h w)).val = c w) ∧ ∀ w ∈ U, ContinuousAt h w := by
  classical
  letI := F.geom.total_hausdorff
  have hex : ∀ w, ∃ z : (F.geom.norm s).surface.carrier,
      w ∈ U → ((F.geom.norm s).ν z).val = c w := by
    intro w
    by_cases hw : w ∈ U
    · obtain ⟨z, hz⟩ := (F.geom.norm s).onto ⟨c w, hf w hw⟩
      exact ⟨z, fun _ => congrArg Subtype.val hz⟩
    · exact ⟨Classical.choice (F.geom.norm s).surface.nonempty, fun h => (hw h).elim⟩
  choose h hh using hex
  refine ⟨h, hh, fun w hw => ?_⟩
  refine (tendsto_iff_ultrafilter h (𝓝 w) (𝓝 (h w))).mpr (fun l hl => ?_)
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (l.map h) (by simp)
  have hz' : Tendsto h l (𝓝 z) := hz
  have h1 : Tendsto (fun w' => ((F.geom.norm s).ν (h w')).val) l
      (𝓝 ((F.geom.norm s).ν z).val) :=
    ((F.geom.norm s).smooth.continuous.tendsto z).comp hz'
  have h2 : Tendsto (fun w' => ((F.geom.norm s).ν (h w')).val) l (𝓝 (c w)) := by
    refine ((hc.continuousAt (hU.mem_nhds hw)).tendsto.mono_left hl).congr' ?_
    filter_upwards [hl (hU.mem_nhds hw)] with w' hw'
    exact (hh w' hw').symm
  have h3 : ((F.geom.norm s).ν z).val = c w := tendsto_nhds_unique h1 h2
  have h4 : z = h w := by
    refine (F.geom.norm s).unique_lift z (h w) ?_ (Subtype.ext (h3.trans (hh w hw).symm))
    rw [h3]
    exact hs w hw
  rwa [h4] at hz'

/-- A continuous lift of a holomorphic family of points is holomorphic. -/
theorem lift_holomorphic (F : CurveFamilyData g n) (s : F.B) (c : ℂ → F.T) {U : Set ℂ}
    (hU : IsOpen U) (hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω c U)
    (h : ℂ → (F.geom.norm s).surface.carrier)
    (hh : ∀ w ∈ U, ((F.geom.norm s).ν (h w)).val = c w) (hcont : ∀ w ∈ U, ContinuousAt h w)
    {w : ℂ} (hw : w ∈ U) : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w := by
  let q : (F.geom.norm s).surface.carrier → F.T := fun z => ((F.geom.norm s).ν z).val
  have hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω q := F.holNorm s
  let z0 := h w
  let e := chartAt ℂ z0
  let p0 := q z0
  let ct := chartAt (TotalModel g n) p0
  let ζ0 := e z0
  let P : ℂ → TotalModel g n := fun ζ => ct (q (e.symm ζ))
  have hq0 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) q z0 :=
    (hq z0).mdifferentiableAt le_top
  have hP : ContDiffAt ℂ ω P ζ0 := by
    have h1 := (contMDiffAt_iff.mp (hq z0)).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id] at h1
    exact h1.contDiffAt univ_mem
  have hD : fderiv ℂ P ζ0 = (show ℂ →L[ℂ] TotalModel g n from
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) q z0) := by
    have h1 := hq0.mfderiv
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at h1
    exact h1.symm
  have h10 : fderiv ℂ P ζ0 1 ≠ 0 := by
    intro h0
    rw [hD] at h0
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) q z0 (1 : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) q z0 (0 : ℂ) :=
      ((mfderiv_real_apply' hq0 (1 : ℂ)).trans h0).trans
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) q z0).map_zero.symm
    exact one_ne_zero (show (1 : ℂ) = 0 from (F.geom.norm s).immersion z0 h1)
  obtain ⟨i, hi⟩ : ∃ i, fderiv ℂ P ζ0 1 i ≠ 0 := Function.ne_iff.mp h10
  let lam : TotalModel g n →L[ℂ] ℂ := (fderiv ℂ P ζ0 1 i)⁻¹ • ContinuousLinearMap.proj i
  let f : ℂ → ℂ := fun ζ => lam (P ζ)
  have hf : ContDiffAt ℂ ω f ζ0 := lam.contDiff.contDiffAt.comp ζ0 hP
  have hfd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) ζ0 := by
    have h1 : HasFDerivAt f (lam.comp (fderiv ℂ P ζ0)) ζ0 :=
      lam.hasFDerivAt.comp ζ0 (hP.differentiableAt le_top).hasFDerivAt
    convert h1 using 1
    refine ContinuousLinearMap.ext_ring ?_
    show (1 : ℂ) = (fderiv ℂ P ζ0 1 i)⁻¹ * fderiv ℂ P ζ0 1 i
    rw [inv_mul_cancel₀ hi]
  obtain ⟨Φ, hζΦ, hΦ, -, hΦsymm⟩ :=
    exists_analytic_chart f ζ0 hf (ContinuousLinearEquiv.refl ℂ ℂ) hfd
  have hcw : c w = p0 := (hh w hw).symm
  have hG : ContDiffAt ℂ ω (fun w' => lam (ct (c w'))) w := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w' => ct (c w')) w := by
      have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ct (c w) := by
        rw [hcw]
        exact contMDiffOn_chart.contMDiffAt (ct.open_source.mem_nhds (mem_chart_source _ p0))
      exact h2.comp w (hc.contMDiffAt (hU.mem_nhds hw))
    exact lam.contDiff.contDiffAt.comp w h1.contDiffAt
  have hze : z0 ∈ e.source := mem_chart_source ℂ z0
  have hev : h =ᶠ[𝓝 w] fun w' => e.symm (Φ.symm (lam (ct (c w')))) := by
    have h1 : ∀ᶠ w' in 𝓝 w, w' ∈ U := hU.mem_nhds hw
    have h2 : ∀ᶠ w' in 𝓝 w, h w' ∈ e.source := hcont w hw (e.open_source.mem_nhds hze)
    have h3 : ∀ᶠ w' in 𝓝 w, e (h w') ∈ Φ.source :=
      (ContinuousAt.comp (g := e) (e.continuousAt hze) (hcont w hw))
        (Φ.open_source.mem_nhds hζΦ)
    filter_upwards [h1, h2, h3] with w' a1 a2 a3
    have h4 : Φ (e (h w')) = lam (ct (c w')) := by
      rw [hΦ]
      show lam (ct (q (e.symm (e (h w'))))) = _
      rw [e.left_inv a2]
      exact congrArg (fun y => lam (ct y)) (hh w' a1)
    show h w' = e.symm (Φ.symm (lam (ct (c w'))))
    rw [← h4, Φ.left_inv a3, e.left_inv a2]
  have hGw : lam (ct (c w)) = Φ ζ0 := by
    rw [hΦ]
    show _ = lam (ct (q (e.symm (e z0))))
    rw [e.left_inv hze, hcw]
  have hΦG : ContDiffAt ℂ ω (fun w' => Φ.symm (lam (ct (c w')))) w := by
    refine ContDiffAt.comp w (hΦsymm _ ?_) hG
    show lam (ct (c w)) ∈ Φ.target
    rw [hGw]
    exact Φ.map_source hζΦ
  have hes : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (Φ.symm (lam (ct (c w)))) := by
    rw [hGw, Φ.left_inv hζΦ]
    exact contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hze))
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w' => e.symm (Φ.symm (lam (ct (c w'))))) w :=
    hes.comp w hΦG.contMDiffAt
  exact hcomp.congr_of_eventuallyEq hev

/-- The lift of a fibre coordinate has nonzero derivative. -/
theorem lift_deriv_ne_zero (F : CurveFamilyData g n) (s : F.B) (c : ℂ → F.T) {U : Set ℂ}
    (hU : IsOpen U) (φ : F.T → ℂ) {W : Set F.T} (hW : IsOpen W)
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W) (hcW : ∀ w ∈ U, c w ∈ W)
    (hφc : ∀ w ∈ U, φ (c w) = w) (h : ℂ → (F.geom.norm s).surface.carrier)
    (hh : ∀ w ∈ U, ((F.geom.norm s).ν (h w)).val = c w) {w : ℂ} (hw : w ∈ U)
    (hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w) :
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ) ≠ 0 := by
  let q : (F.geom.norm s).surface.carrier → F.T := fun z => ((F.geom.norm s).ν z).val
  have hqW : q (h w) ∈ W := by
    show ((F.geom.norm s).ν (h w)).val ∈ W
    rw [hh w hw]
    exact hcW w hw
  have hd1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (φ ∘ q) (h w) :=
    ((hφ.contMDiffAt (hW.mem_nhds hqW)).comp (h w) (F.holNorm s (h w))).mdifferentiableAt le_top
  have hid : ((φ ∘ q) ∘ h) =ᶠ[𝓝 w] id := by
    filter_upwards [hU.mem_nhds hw] with w' a
    show φ (((F.geom.norm s).ν (h w')).val) = w'
    rw [hh w' a]
    exact hφc w' a
  have hc' := mfderiv_comp w hd1 (hol.mdifferentiableAt le_top)
  rw [hid.mfderiv_eq, mfderiv_id] at hc'
  intro h0
  have h1 := DFunLike.congr_fun hc' (1 : ℂ)
  have h2 : (1 : ℂ) = (0 : ℂ) := by
    refine h1.trans ?_
    show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (φ ∘ q) (h w)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ)) = _
    rw [h0]
    exact (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (φ ∘ q) (h w)).map_zero
  exact one_ne_zero h2

/-- A holomorphic fibre coordinate at a smooth point, lifted to the normalizations of all
nearby fibres. -/
theorem exists_fibre_chart (F : CurveFamilyData g n) (hg : stableRange g n) (b : F.B) (x : F.T)
    (hx : F.F.proj x = b)
    (hs : x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ (r : ℝ) (V : Set F.B) (W : Set F.T) (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T),
      0 < r ∧ IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ x ∈ W ∧
      ContinuousOn (fun p : ℂ × F.B => ψ p.1 p.2) (ball (0 : ℂ) r ×ˢ V) ∧ ContinuousOn φ W ∧
      φ x = 0 ∧ ψ 0 b = x ∧
      (∀ y ∈ W, y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∧
        F.F.proj y ∈ V ∧ φ y ∈ ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) ∧
      (∀ w ∈ ball (0 : ℂ) r, ∀ s ∈ V, ψ w s ∈ W ∧ F.F.proj (ψ w s) = s ∧ φ (ψ w s) = w) ∧
      ∀ s ∈ V, ∃ h : ℂ → (F.geom.norm s).surface.carrier, ∀ w ∈ ball (0 : ℂ) r,
        ((F.geom.norm s).ν (h w)).val = ψ w s ∧ ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w ∧
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ) ≠ 0 := by
  obtain ⟨r, V, W, φ, ψ, hr, hV, hbV, hW, hxW, hWV, hφ, hψ, h1, h2, h3, -, -⟩ :=
    exists_product_chart_at_smooth g n hg F b x hx hs
  have hsec : ∀ w ∈ ball (0 : ℂ) r, ∀ t ∈ V,
      ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (fun t => ψ w t) t := by
    intro w hw t ht
    have h4 := hψ.contMDiffAt ((isOpen_ball.prod hV).mem_nhds (show (w, t) ∈ _ from ⟨hw, ht⟩))
    exact ContMDiffAt.comp (g := fun p : ℂ × F.B => ψ p.1 p.2) t h4
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hfib : ∀ w ∈ ball (0 : ℂ) r, ∀ t ∈ V,
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => ψ w t) w := by
    intro w hw t ht
    have h4 := hψ.contMDiffAt ((isOpen_ball.prod hV).mem_nhds (show (w, t) ∈ _ from ⟨hw, ht⟩))
    exact ContMDiffAt.comp (g := fun p : ℂ × F.B => ψ p.1 p.2) w h4
      (contMDiffAt_id.prod_mk contMDiffAt_const)
  have hsm : ∀ y ∈ W, y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro y hy
    have hyV : F.F.proj y ∈ V := hWV hy
    refine mem_smoothLocus_of_section F (σ := fun t => ψ (φ y) t) (s := F.F.proj y)
      ((hsec _ (h2 y hy).1 _ hyV).mdifferentiableAt le_top) (h2 y hy).2 ?_
    filter_upwards [hV.mem_nhds hyV] with t ht
    exact (h1 _ (h2 y hy).1 t ht).2.1
  have h0 : ψ 0 b = x := by
    have h4 := (h2 x hxW).2
    rwa [h3, hx] at h4
  refine ⟨r, V, W, φ, ψ, hr, hV, hbV, hW, hxW, hψ.continuousOn, hφ.continuousOn, h3, h0,
    fun y hy => ⟨hsm y hy, hWV hy, (h2 y hy).1, (h2 y hy).2⟩, h1, fun s hsV => ?_⟩
  have hcU : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => ψ w s) (ball (0 : ℂ) r) :=
    fun w hw => (hfib w hw s hsV).contMDiffWithinAt
  obtain ⟨h, hh, hcont⟩ := exists_continuous_lift F s (fun w => ψ w s) isOpen_ball
    hcU.continuousOn (fun w hw => (h1 w hw s hsV).2.1) (fun w hw => hsm _ (h1 w hw s hsV).1)
  have hol : ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w :=
    fun w hw => lift_holomorphic F s (fun w => ψ w s) isOpen_ball hcU h hh hcont hw
  exact ⟨h, fun w hw => ⟨hh w hw, hol w hw, lift_deriv_ne_zero F s (fun w => ψ w s)
    isOpen_ball φ hW hφ (fun w hw => (h1 w hw s hsV).1) (fun w hw => (h1 w hw s hsV).2.2)
    h hh hw (hol w hw)⟩⟩

/-- The complex derivative of a coordinate of a surface, as a number. -/
def coordDeriv (S : AN.NormalizingSurface) (h : ℂ → S.carrier) (w : ℂ) : ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ)

/-- The real derivative of a holomorphic coordinate is complex linear. -/
theorem mfderiv_real_coordinate (S : AN.NormalizingSurface) (h : ℂ → S.carrier) {w : ℂ}
    (hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w ∧ ∀ a : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w a = (a * coordDeriv S h w : ℂ) := by
  have h1 := (hh.mdifferentiableAt le_top).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w
      ((show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h3 := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h3 ⊢
    exact h3.restrictScalars ℝ
  refine ⟨h2.mdifferentiableAt, fun a => ?_⟩
  rw [h2.mfderiv]
  have h4 := (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w).map_smul a 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h4
  exact h4

section Target

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- A map satisfying the Cauchy–Riemann equations is a `J`-holomorphic disc in a holomorphic
coordinate. -/
theorem holomorphicOn_comp (S : AN.NormalizingSurface) (u : S.carrier → X)
    (h : ℂ → S.carrier) {U : Set ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u)
    (hh : ∀ w ∈ U, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w)
    (hcr : ∀ z (a : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (Complex.I * a : ℂ) =
      J.ac.endo (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z a)) :
    HolomorphicOn J (u ∘ h) U := by
  have hs : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h w := by
    intro w hw
    have h2 := contMDiffAt_iff.mp (hh w hw)
    refine contMDiffAt_iff.mpr ⟨h2.1, ?_⟩
    have h3 := h2.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h3 ⊢
    exact (h3.restrict_scalars ℝ).of_le le_top
  refine ⟨fun w hw => ((hu (h w)).comp w (hs w hw)).contMDiffWithinAt, fun w hw => ?_⟩
  obtain ⟨hd, hk⟩ := mfderiv_real_coordinate S h (hh w hw)
  have hud : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w) :=
    (hu (h w)).mdifferentiableAt (by decide)
  rw [mfderiv_comp w hud hd]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w Complex.I) =
    J.ac.endo (u (h w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w (1 : ℂ)))
  rw [hk Complex.I, hk 1, one_mul]
  exact hcr (h w) _

/-- A holomorphic coordinate with nonzero derivative does not change the image of the
derivative. -/
theorem range_mfderiv_comp (S : AN.NormalizingSurface) (u : S.carrier → X)
    (h : ℂ → S.carrier) {w : ℂ} (hud : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w))
    (hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w)
    (hk0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ) ≠ 0) (v : E) :
    (∃ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ h) w a : E) = v) ↔
      ∃ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w) a : E) = v := by
  obtain ⟨hd, hk⟩ := mfderiv_real_coordinate S h hh
  rw [mfderiv_comp w hud hd]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w a, rfl⟩
  · rintro ⟨a, rfl⟩
    have hk' : coordDeriv S h w ≠ 0 := hk0
    let a' : ℂ := a
    refine ⟨a' / coordDeriv S h w, ?_⟩
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h w (a' / coordDeriv S h w)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w) a
    rw [hk (a' / coordDeriv S h w)]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (h w)) (div_mul_cancel₀ a' hk')

end Target

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Lift
