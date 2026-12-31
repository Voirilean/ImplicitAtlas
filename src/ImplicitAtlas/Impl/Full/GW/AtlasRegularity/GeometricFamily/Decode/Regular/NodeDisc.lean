import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Helpers

/-!
# Punctured disc connectedness and cylindrical derivative lower bound
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Metric Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

/-- A punctured open disk in `ℂ` is preconnected. -/
theorem isPreconnected_ball_diff_zero {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (ball (0 : ℂ) ρ \ {0}) := by
  let S : Set ℂ := ball (0 : ℂ) ρ \ {0}
  let u₀ : ℂ := ((ρ / 2 : ℝ) : ℂ)
  have hu₀ : u₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [mem_ball_zero_iff, u₀, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hρ)]
      linarith
    · simp only [mem_singleton_iff, u₀, Complex.ofReal_eq_zero]
      linarith
  have hjoin : ∀ u ∈ S, JoinedIn S u u₀ := by
    intro u hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu.2
    have hu_lt : ‖u‖ < ρ := mem_ball_zero_iff.1 hu.1
    let u₁ : ℂ := ((ρ / 2) / ‖u‖) • u
    have hj1 : JoinedIn S u u₁ := by
      let γ : unitInterval → ℂ := fun t => ((1 - (t : ℝ)) + (t : ℝ) * ((ρ / 2) / ‖u‖)) • u
      have hγ_cont : Continuous γ := by fun_prop
      let pγ : Path u u₁ :=
        { toFun := γ
          continuous_toFun := hγ_cont
          source' := by simp [γ]
          target' := by simp [γ, u₁] }
      refine ⟨pγ, fun t => ?_⟩
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      let c : ℝ := (1 - (t : ℝ)) + (t : ℝ) * ((ρ / 2) / ‖u‖)
      have hc_pos : 0 < c := by
        have h1 : 0 ≤ 1 - (t : ℝ) := by linarith
        by_cases ht : (t : ℝ) = 0
        · simp [c, ht]
        · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          have h2 : 0 < (t : ℝ) * ((ρ / 2) / ‖u‖) := mul_pos ht' (div_pos (half_pos hρ) hu_pos)
          change 0 < (1 - (t : ℝ)) + (t : ℝ) * ((ρ / 2) / ‖u‖)
          linarith
      have hnorm : ‖pγ t‖ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (ρ / 2) := by
        change ‖c • u‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        dsimp only [c]
        rw [add_mul, mul_assoc, div_mul_cancel₀ (ρ / 2) hu_pos.ne']
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hnorm]
        have h1 : (1 - (t : ℝ)) * ‖u‖ ≤ (1 - (t : ℝ)) * ρ :=
          mul_le_mul_of_nonneg_left hu_lt.le (by linarith)
        by_cases ht : (t : ℝ) = 0
        · simpa [ht] using hu_lt
        · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          have : (t : ℝ) * (ρ / 2) < (t : ℝ) * ρ := by nlinarith
          linarith
      · show pγ t ≠ 0
        rw [← norm_pos_iff, hnorm]
        have heq : (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * (ρ / 2) = c * ‖u‖ := by
          dsimp only [c]; rw [add_mul, mul_assoc, div_mul_cancel₀ (ρ / 2) hu_pos.ne']
        rw [heq]
        exact mul_pos hc_pos hu_pos
    have hj2 : JoinedIn S u₁ u₀ := by
      let γ : unitInterval → ℂ := fun t =>
        ((ρ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg u : ℝ) : ℂ))
      have hγ_cont : Continuous γ := by fun_prop
      have hsrc : γ 0 = u₁ := by
        simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul]
        have hpolar : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
          rw [Complex.norm_eq_abs]; exact Complex.abs_mul_exp_arg_mul_I u
        rw [mul_comm Complex.I]
        have h1 : u₁ = ((ρ / 2 : ℝ) : ℂ) * (u / (‖u‖ : ℂ)) := by
          simp only [u₁, Complex.real_smul, Complex.ofReal_div]; ring
        have hne : ((‖u‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu_pos.ne'
        rw [h1]
        congr 1
        rw [eq_div_iff hne, mul_comm]
        exact hpolar
      let pγ : Path u₁ u₀ :=
        { toFun := γ
          continuous_toFun := hγ_cont
          source' := hsrc
          target' := by simp [γ, u₀] }
      refine ⟨pγ, fun t => ?_⟩
      have hnorm : ‖pγ t‖ = ρ / 2 := by
        simp only [pγ, Path.coe_mk_mk, γ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hρ), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨by rw [mem_ball_zero_iff, hnorm]; linarith, ?_⟩
      show pγ t ≠ 0
      rw [← norm_pos_iff, hnorm]
      exact half_pos hρ
    exact hj1.trans hj2
  have hpc : IsPathConnected S := ⟨u₀, hu₀, fun {u} hu => (hjoin u hu).symm⟩
  exact hpc.isConnected.isPreconnected

/-- The linear exponent in `disc y = Complex.exp (discLin y)`. -/
def discLin : PlaneCoord →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨-v 1, -(2 * Real.pi * v 0)⟩
      map_add' := fun u v => by apply Complex.ext <;> (simp; try ring)
      map_smul' := fun c v => by apply Complex.ext <;> (simp; try ring) }

theorem disc_eq_exp (y : PlaneCoord) : disc y = Complex.exp (discLin y) := by
  apply Complex.ext
  · simp [disc, endToDisc, discLin, Complex.exp_re, Real.cos_neg]
  · simp [disc, endToDisc, discLin, Complex.exp_im, Real.sin_neg]

theorem norm_fderiv_disc_ge (y v : PlaneCoord) :
    Real.exp (-y 1) * ‖v‖ ≤ ‖fderiv ℝ disc y v‖ := by
  have hexp_fd : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (discLin y))).restrictScalars ℝ)
      (discLin y) :=
    (Complex.hasDerivAt_exp (discLin y)).hasFDerivAt.restrictScalars ℝ
  have hfd : HasFDerivAt disc
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (discLin y))).restrictScalars ℝ).comp discLin) y :=
    (hexp_fd.comp y discLin.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => disc_eq_exp z)
  rw [hfd.fderiv]
  have happ :
      ((((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (discLin y))).restrictScalars ℝ).comp discLin) : PlaneCoord →L[ℝ] ℂ) v =
      disc y * discLin v := by
    simp [disc_eq_exp, mul_comm]
  rw [happ, norm_mul]
  have hnorm_disc : ‖disc y‖ = Real.exp (-y 1) := by
    rw [disc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp]; simp [discLin]
  rw [hnorm_disc]
  gcongr
  have hsq : ‖v‖ ^ 2 ≤ ‖discLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Complex.norm_eq_abs, Complex.abs_apply,
      Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
    simp only [discLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, sq_abs]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : v 0 ^ 2 ≤ (2 * Real.pi * v 0) ^ 2 := by
      have : 1 ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (v 0)]
    nlinarith
  nlinarith [norm_nonneg v, norm_nonneg (discLin v)]

/-- Given a local branch coordinate `ζ` near a node preimage `z₀`, constructs a local smooth
cylindrical lift `ψ` around any punctured point `w ∈ ball 0 ρ \ {0}` with `‖fderiv ℝ ψ w‖ ≤ c₂ / (c₁ * ‖w‖)`. -/
theorem exists_cyl_lift {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {z₀ : g.D.Riem p} {j : Fin g.D.N} (ha : p.1 j = 0) (b : Bool)
    {ρ c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) {ζ : ℂ → ℂ}
    (hφ_tgt : ∀ w ∈ ball 0 ρ, w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) z₀).target)
    (hζ_lower : ∀ w ∈ ball 0 ρ, c₁ * ‖w‖ ≤ ‖ζ w‖)
    (hζ_deriv : ∀ w ∈ ball 0 ρ, ‖fderiv ℝ ζ w‖ ≤ c₂)
    (hζ_lt_exp : ∀ w ∈ ball 0 ρ, ‖ζ w‖ < Real.exp (-1))
    (hpair_eq : ∀ w ∈ ball 0 ρ,
      (g.D.norm p).ν ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) =
        g.c.pair p j (if b then (ζ w, 0) else (0, ζ w)))
    (hζ_def : ∀ w ∈ ball 0 ρ,
      ζ w = if b then (g.c.xy j ((g.D.norm p).ν
        ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀))).val).1
      else (g.c.xy j ((g.D.norm p).ν
        ((extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀))).val).2)
    {w : ℂ} (hw : w ∈ ball 0 ρ \ {0}) :
    ∃ y : PlaneCoord, valid 0 (y 1) ∧ y ∈ wide 0 ∧ y 1 = -Real.log ‖ζ w‖ ∧
      g.c.cyl p j b y = (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w + extChartAt 𝓘(ℝ, ℂ) z₀ z₀) ∧
      disc y = ζ w ∧
      ∃ ψ : ℂ → PlaneCoord, ContDiffAt ℝ ∞ ψ w ∧ ψ w = y ∧
        (∀ᶠ w' in 𝓝 w,
          g.c.cyl p j b (ψ w') =
            (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)) ∧
        ‖fderiv ℝ ψ w‖ ≤ c₂ / (c₁ * ‖w‖) := by
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let Φ : ℂ → g.D.Riem p := fun w' => φ.symm (w' + φ z₀)
  obtain ⟨_, _, hnode_j⟩ := hg.2.2.1.2 p hp
  obtain ⟨_, _, hxy_left, hcyl_all⟩ := hnode_j j
  dsimp only at hxy_left hcyl_all
  rw [ha] at hxy_left hcyl_all
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw.2
  have hζw_pos : 0 < ‖ζ w‖ := lt_of_lt_of_le (mul_pos hc₁_pos hw_pos) (hζ_lower w hw.1)
  obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero (norm_pos_iff.1 hζw_pos)
  have hlog : Real.log ‖ζ w‖ < -1 := by
    have := Real.log_lt_log hζw_pos (hζ_lt_exp w hw.1)
    rwa [Real.log_exp] at this
  have hval : valid 0 (y 1) := ⟨by linarith, Or.inl rfl⟩
  have hwide : y ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  obtain ⟨hcyl_sm, hcyl_prop⟩ := hcyl_all b
  obtain ⟨hend, hreg_y, hbij_y, _, _⟩ := hcyl_prop y hwide
  have hbox : box 0 b y = if b then (ζ w, 0) else (0, ζ w) := by cases b <;> simp [box, hdisc]
  have hcyl_eq : g.c.cyl p j b y = Φ w := (g.D.norm p).unique_lift _ _ hreg_y (by
    rw [show (g.D.norm p).ν (g.c.cyl p j b y) = g.c.endPt p j b y from rfl,
      hend, hbox, ← hpair_eq w hw.1])
  let F_cyl : PlaneCoord → ℂ := fun y' => φ (g.c.cyl p j b y') - φ z₀
  have hwide_open : IsOpen (wide 0) := by
    simpa [wide] using isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hcyl_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) y :=
    hcyl_sm.contMDiffAt (hwide_open.mem_nhds hwide)
  have hφ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (Φ w) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).contMDiffAt
      (by rw [← extChartAt_source 𝓘(ℝ, ℂ) z₀]
          exact (isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
            (φ.map_target (hφ_tgt w hw.1)))
  have hφ_at' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (g.c.cyl p j b y) := by rwa [hcyl_eq]
  have hF_cd : ContDiffAt ℝ ∞ F_cyl y :=
    (contMDiffAt_iff_contDiffAt.1 (hφ_at'.comp y hcyl_at)).sub contDiffAt_const
  have hF_val : F_cyl y = w := by
    dsimp only [F_cyl]; rw [hcyl_eq, φ.right_inv (hφ_tgt w hw.1)]; ring
  have hφ_bij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (Φ w)) := by
    have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ (Φ w)) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (x := z₀) (n := ∞)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
          (by rw [φ.right_inv (hφ_tgt w hw.1)]; exact hφ_tgt w hw.1))
    have hdφ := hφ_at.mdifferentiableAt (by simp)
    have hdψ := hψ_at.mdifferentiableAt (by simp)
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (Φ w))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (Φ w)) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← mfderiv_comp (Φ w) hdψ hdφ]
      have hev : (φ.symm ∘ φ) =ᶠ[𝓝 (Φ w)] id := by
        filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
          (φ.map_target (hφ_tgt w hw.1))] with z hz; exact φ.left_inv hz
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (Φ w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (Φ w))) = ContinuousLinearMap.id ℝ ℂ := by
      have hlr : φ.symm (φ (Φ w)) = Φ w := φ.left_inv (φ.map_target (hφ_tgt w hw.1))
      have hc := mfderiv_comp (φ (Φ w)) (by simpa [hlr] using hdφ) hdψ
      rw [hlr] at hc; rw [← hc]
      have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (φ (Φ w))] id := by
        filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
          (by rw [φ.right_inv (hφ_tgt w hw.1)]; exact hφ_tgt w hw.1)] with z hz; exact φ.right_inv hz
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    exact ⟨fun a₁ a₂ h => by
      have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (Φ w))) h
      simpa using (DFunLike.congr_fun h1 a₁).symm.trans (this.trans (DFunLike.congr_fun h1 a₂)),
      fun a => ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (Φ w)) a, DFunLike.congr_fun h2 a⟩⟩
  have hF_bij : Function.Bijective (fderiv ℝ F_cyl y) := by
    rw [show fderiv ℝ F_cyl y = fderiv ℝ (φ ∘ g.c.cyl p j b) y from fderiv_sub_const (φ z₀),
      ← mfderiv_eq_fderiv,
      mfderiv_comp y (hφ_at'.mdifferentiableAt (by simp)) (hcyl_at.mdifferentiableAt (by simp))]
    exact (by rwa [hcyl_eq] : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g.c.cyl p j b y))).comp hbij_y
  let L_cyl : PlaneCoord ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F_cyl y).toLinearMap hF_bij).toContinuousLinearEquiv
  have hF_fd : HasFDerivAt F_cyl (L_cyl : PlaneCoord →L[ℝ] ℂ) y :=
    (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ψ : ℂ → PlaneCoord := hF_cd.localInverse hF_fd (by simp)
  have hψ_cd : ContDiffAt ℝ ∞ ψ w := by simpa [hF_val] using hF_cd.to_localInverse hF_fd (by simp)
  have hψ_val : ψ w = y := by simpa [hF_val] using hF_cd.localInverse_apply_image hF_fd (by simp)
  have hψ_right : ∀ᶠ w' in 𝓝 w, F_cyl (ψ w') = w' := by
    simpa [hF_val] using (hF_cd.hasStrictFDerivAt' hF_fd (by simp)).eventually_right_inverse
  have hcyl_ψ : ∀ᶠ w' in 𝓝 w, g.c.cyl p j b (ψ w') = Φ w' := by
    have hsrc : ∀ᶠ w' in 𝓝 w, g.c.cyl p j b (ψ w') ∈ φ.source :=
      ((by rw [hψ_val]; exact hcyl_at.continuousAt : ContinuousAt (g.c.cyl p j b) (ψ w)).comp
        hψ_cd.continuousAt).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
          (by change g.c.cyl p j b (ψ w) ∈ φ.source
              rw [hψ_val, hcyl_eq]; exact φ.map_target (hφ_tgt w hw.1)))
    filter_upwards [hψ_right, hsrc, isOpen_ball.mem_nhds hw.1] with w' hr hs hw'
    exact φ.injOn hs (φ.map_target (hφ_tgt w' hw'))
      (by rw [φ.right_inv (hφ_tgt w' hw')]; exact eq_add_of_sub_eq hr)
  have hdisc_ψ : ∀ᶠ w' in 𝓝 w, disc (ψ w') = ζ w' := by
    have hwide_ev : ∀ᶠ w' in 𝓝 w, ψ w' ∈ wide 0 :=
      hψ_cd.continuousAt.preimage_mem_nhds (hwide_open.mem_nhds (by rwa [hψ_val]))
    filter_upwards [hcyl_ψ, hwide_ev, isOpen_ball.mem_nhds hw.1] with w' hce hwy hw'
    have hνw' : (g.D.norm p).ν (Φ w') = g.c.pair p j (box 0 b (ψ w')) := by
      rw [← hce]; exact (hcyl_prop (ψ w') hwy).1
    have hbox_ann : box 0 b (ψ w') ∈ ann 0 2 := by
      have hlt2 : ‖disc (ψ w')‖ < 2 := by
        rw [disc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp]
        simp only [discLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        have : Real.exp (-(ψ w' 1)) < Real.exp (1 / 4) := Real.exp_lt_exp.2 (by linarith [hwy.1])
        have h2 : Real.exp (1 / 4 : ℝ) < 2 := by
          have hle := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 2)
            (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at hle; linarith [(abs_le.1 hle).2]
        linarith
      cases b <;> simpa [box, ann, ← Complex.norm_eq_abs] using hlt2
    have hxy_box : g.c.xy j ((g.D.norm p).ν (Φ w')).val = box 0 b (ψ w') := by
      rw [hνw']; exact hxy_left _ hbox_ann
    rw [hζ_def w' hw', hxy_box]; cases b <;> simp [box]
  have hfd_ψ_bd : ‖fderiv ℝ ψ w‖ ≤ c₂ / (c₁ * ‖w‖) := by
    have hcomp_fd : (fderiv ℝ disc y).comp (fderiv ℝ ψ w) = fderiv ℝ ζ w := by
      have hdisc_d : DifferentiableAt ℝ disc (ψ w) :=
        (((Complex.hasDerivAt_exp (discLin (ψ w))).hasFDerivAt.restrictScalars ℝ).differentiableAt.comp
          (ψ w) discLin.differentiableAt).congr_of_eventuallyEq
          (Eventually.of_forall fun z => disc_eq_exp z)
      have hc := fderiv_comp w hdisc_d (hψ_cd.differentiableAt (by simp))
      rw [hψ_val] at hc; rw [← hc]; exact Filter.EventuallyEq.fderiv_eq hdisc_ψ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := norm_fderiv_disc_ge y (fderiv ℝ ψ w u)
    have happ : fderiv ℝ disc y (fderiv ℝ ψ w u) = fderiv ℝ ζ w u := DFunLike.congr_fun hcomp_fd u
    rw [happ, hy1, neg_neg, Real.exp_log hζw_pos] at h1
    have h3 : ‖fderiv ℝ ζ w u‖ ≤ c₂ * ‖u‖ :=
      ((fderiv ℝ ζ w).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hζ_deriv w hw.1) (norm_nonneg u))
    have h4 : c₁ * ‖w‖ * ‖fderiv ℝ ψ w u‖ ≤ c₂ * ‖u‖ :=
      (mul_le_mul_of_nonneg_right (hζ_lower w hw.1) (norm_nonneg _)).trans (h1.trans h3)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc₁_pos hw_pos)]; linarith
  exact ⟨y, hval, hwide, hy1, hcyl_eq, hdisc, ψ, hψ_cd, hψ_val, hcyl_ψ, hfd_ψ_bd⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
