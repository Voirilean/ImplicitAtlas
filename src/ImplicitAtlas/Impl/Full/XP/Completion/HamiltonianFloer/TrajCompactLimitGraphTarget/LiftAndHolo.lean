import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.SymplecticTarget
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Energy

/-!
# Graph Lift, Bubble Constancy, `FloerEquation` Recovery, and Bubble Energy

Proves parameter matching for `mkPoint`, constancy of `T.cylinder i c` on bubble branches via
Liouville's theorem, the smooth local logarithm and differential of the cylinder lift into
`TorusS`, and establishes:
- `floerEq_of_holomorphic_proof`
- `bubble_energy_eq_proof`
- `lift_holomorphicOn`
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit

section LiftBasic

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

theorem hasMFDerivAt_prodMk {E₀ E₁ E₂ M₀ M₁ M₂ : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f₁ : M₀ → M₁} {f₂ : M₀ → M₂} {x : M₀} {L₁ : E₀ →L[ℝ] E₁} {L₂ : E₀ →L[ℝ] E₂}
    (h₁ : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) f₁ x L₁)
    (h₂ : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₂) f₂ x L₂) :
    letI : ChartedSpace (E₁ × E₂) (M₁ × M₂) := chartedSpaceProd
    HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁ × E₂) (fun y => (f₁ y, f₂ y)) x (L₁.prod L₂) := by
  letI : ChartedSpace (E₁ × E₂) (M₁ × M₂) := chartedSpaceProd
  refine ⟨h₁.1.prod h₂.1, ?_⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hf₁ : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) x f₁) L₁
      (extChartAt 𝓘(ℝ, E₀) x x) := by
    have := h₁.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hf₂ : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₂) x f₂) L₂
      (extChartAt 𝓘(ℝ, E₀) x x) := by
    have := h₂.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hfun : writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁ × E₂) x (fun y => (f₁ y, f₂ y)) =
      fun z => (writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) x f₁ z,
                writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₂) x f₂ z) := by
    ext z <;> rfl
  rw [hfun]
  exact hf₁.prod hf₂

omit [TopologicalSpace X] in
theorem paramAt_mkPoint_eq_line {k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k)
    (x : X) (t : AN.AngleCircle) (s₀ s : ℝ) (θ : TParam n)
    (hθ : paramMap n θ = p.line i s₀) (hs : |s - s₀| < 1) :
    paramAt (mkPoint x t (s - s₀) θ) = p.line i s := by
  unfold paramAt morseFlowParam mkPoint
  dsimp only
  rw [psi_proj_eq hs.le, hθ]
  exact morseFlow_eq_line p i s₀ s

omit [TopologicalSpace X] in
@[simp] theorem timeAt_mkPoint (x : X) (t : AN.AngleCircle) (s : ℝ) (θ : TParam n) :
    timeAt (mkPoint x t s θ) = AN.unitCircleToAngle.symm t := rfl

end LiftBasic

/-! ### Bubble constancy via Liouville's theorem -/

section BubbleConstancy

/-- On any bubble branch (`c ≠ T.main i`), `T.cylinder i c` is constant on `AN.RiemannSphere`. -/
theorem cylinder_bubble_const {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) (hbub : c ≠ T.main i) (x y : AN.RiemannSphere) :
    T.cylinder i c x = T.cylinder i c y := by
  let Z : AN.RiemannSphere → ℂ := fun z => (T.cylinder i c z).coord
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i c = Set.univ := by
    simp [AN.cylinderDomain, hbub]
  have hZ_md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z := by
    rw [← mdifferentiableOn_univ, ← hdom]
    exact T.cylinder_holomorphic i c hc
  have hZ_cont : Continuous Z := hZ_md.continuous
  let f : ℂ → ℂ := fun z => Z (OnePoint.some z)
  have hf_diff : Differentiable ℂ f := by
    have hcoe_md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some : ℂ → AN.RiemannSphere) := by
      have hch : chartAt ℂ (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 :=
        if_neg (OnePoint.coe_ne_infty 0)
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          AN.RiemannSphere.chart0.symm AN.RiemannSphere.chart0.target := by
        rw [← hch]
        exact contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := OnePoint.some (0 : ℂ))
      have hsymm : (AN.RiemannSphere.chart0.symm : ℂ → AN.RiemannSphere) = OnePoint.some :=
        funext AN.RiemannSphere.chart0_symm_apply
      rw [hsymm] at h1
      intro z
      have hz_mem : z ∈ AN.RiemannSphere.chart0.target := Set.mem_univ z
      have h2 := (h1 z hz_mem).contMDiffAt
        (AN.RiemannSphere.chart0.open_target.mem_nhds hz_mem)
      exact h2.mdifferentiableAt (by simp)
    have hcomp : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := hZ_md.comp hcoe_md
    intro z
    exact mdifferentiableAt_iff_differentiableAt.mp (hcomp z)
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    have hZ_bdd : Bornology.IsBounded (Z '' Set.univ) :=
      (isCompact_univ.image hZ_cont).isBounded
    refine hZ_bdd.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨OnePoint.some z, Set.mem_univ _, rfl⟩
  have hf_const : ∀ z : ℂ, f z = f 0 := fun z =>
    hf_diff.apply_eq_apply_of_bounded hf_bdd z 0
  have hZ_eq : ∀ u : AN.RiemannSphere, Z u = f 0 := by
    intro u
    induction u using OnePoint.rec with
    | coe z => exact hf_const z
    | infty =>
      have htend1 : Tendsto f (coclosedCompact ℂ) (𝓝 (Z OnePoint.infty)) :=
        hZ_cont.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
      have htend2 : Tendsto f (coclosedCompact ℂ) (𝓝 (f 0)) := by
        have : f = fun _ => f 0 := funext hf_const
        rw [this]
        exact tendsto_const_nhds
      haveI : NeBot (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, Filter.neBot_iff]
        intro h
        have hmem : (∅ : Set ℂ) ∈ cocompact ℂ := by rw [h]; trivial
        rw [Filter.mem_cocompact] at hmem
        obtain ⟨K, hK, hsub⟩ := hmem
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
        have hnot : ((|R| + 1 : ℝ) : ℂ) ∉ K := fun hmemK => by
          have h1 := Metric.mem_closedBall.mp (hR hmemK)
          simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h1
          have hpos : 0 ≤ |R| + 1 := by positivity
          rw [abs_of_nonneg hpos] at h1
          linarith [le_abs_self R]
        exact hsub hnot
      exact tendsto_nhds_unique htend1 htend2
  exact AN.Cylinder.coord_injective ((hZ_eq x).trans (hZ_eq y).symm)

end BubbleConstancy

/-! ### Local logarithm and differential of the cylinder lift into `TorusS` -/

section CylinderTorusLift

/-- The cylinder coordinate lifted to `TorusS = CircleL (2π) × CircleL 4`, shifted by `s₀`. -/
def cylTorus {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch) (s₀ : ℝ)
    (x : AN.RiemannSphere) : TorusS :=
  (⟨(T.cylinder i c x).1⟩, CircleL.proj ((T.cylinder i c x).2 - s₀))

theorem isOpen_cylinderDomain {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch) :
    IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i c) := by
  unfold AN.cylinderDomain
  split_ifs
  · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
  · exact isOpen_univ

/-- Locally around any `x₀ ∈ cylinderDomain`, `T.cylinder i c y` is given by `Complex.log (Z y / Z x₀)`. -/
theorem cylinder_eventuallyEq_log {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) {x₀ : AN.RiemannSphere}
    (hx₀ : x₀ ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c) :
    let Z : AN.RiemannSphere → ℂ := fun y => (T.cylinder i c y).coord
    ∃ t₀ : ℝ, ((t₀ : ℝ) : AN.AngleCircle) = (T.cylinder i c x₀).1 ∧
      ∀ᶠ y in 𝓝 x₀,
        T.cylinder i c y =
          (((t₀ + (Complex.log (Z y / Z x₀)).im : ℝ) : AN.AngleCircle),
            (T.cylinder i c x₀).2 + (Complex.log (Z y / Z x₀)).re) := by
  intro Z
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (T.cylinder i c x₀).1
  refine ⟨t₀, ht₀, ?_⟩
  have hZ_contAt : ContinuousAt Z x₀ :=
    ((T.cylinder_holomorphic i c hc).continuousOn.continuousAt
      ((isOpen_cylinderDomain T i c).mem_nhds hx₀))
  have hq_contAt : ContinuousAt (fun y => Z y / Z x₀) x₀ :=
    hZ_contAt.div_const (Z x₀)
  have hq_x₀ : Z x₀ / Z x₀ ∈ Complex.slitPlane := by
    rw [div_self (AN.Cylinder.coord_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have hmem : ∀ᶠ y in 𝓝 x₀, Z y / Z x₀ ∈ Complex.slitPlane :=
    hq_contAt.eventually (Complex.isOpen_slitPlane.mem_nhds hq_x₀)
  filter_upwards [hmem] with y hy
  have hne0 : Z y / Z x₀ ≠ 0 := Complex.slitPlane_ne_zero hy
  have hexp_log : Complex.exp (Complex.log (Z y / Z x₀)) = Z y / Z x₀ :=
    Complex.exp_log hne0
  apply AN.Cylinder.coord_injective
  rw [AN.Cylinder.coord_mk]
  have hZx₀ : Z x₀ = Complex.exp ((T.cylinder i c x₀).2 + t₀ * Complex.I) := by
    have h1 : T.cylinder i c x₀ = ((t₀ : AN.AngleCircle), (T.cylinder i c x₀).2) := by
      ext
      · exact ht₀.symm
      · rfl
    change (T.cylinder i c x₀).coord = _
    rw [h1, AN.Cylinder.coord_mk]
  have hZy : Z y = Z x₀ * Complex.exp (Complex.log (Z y / Z x₀)) := by
    rw [hexp_log, mul_div_cancel₀ _ (AN.Cylinder.coord_ne_zero _)]
  change Z y = _
  calc Z y = Z x₀ * Complex.exp (Complex.log (Z y / Z x₀)) := hZy
    _ = Complex.exp ((T.cylinder i c x₀).2 + t₀ * Complex.I) *
        Complex.exp (Complex.log (Z y / Z x₀)) := by rw [hZx₀]
    _ = Complex.exp ((T.cylinder i c x₀).2 + t₀ * Complex.I +
        Complex.log (Z y / Z x₀)) := by rw [← Complex.exp_add]
    _ = Complex.exp (↑((T.cylinder i c x₀).2 + (Complex.log (Z y / Z x₀)).re) +
        ↑(t₀ + (Complex.log (Z y / Z x₀)).im) * Complex.I) := by
      congr 1
      conv_lhs => rw [← Complex.re_add_im (Complex.log (Z y / Z x₀))]
      push_cast
      ring

theorem contMDiffAt_cylTorus {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) (s₀ : ℝ) {x₀ : AN.RiemannSphere}
    (hx₀ : x₀ ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (cylTorus T i c s₀) x₀ := by
  let Z : AN.RiemannSphere → ℂ := fun y => (T.cylinder i c y).coord
  have hZ_md_on : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z
      (AN.cylinderDomain T.main T.negEnd T.posEnd i c) :=
    T.cylinder_holomorphic i c hc
  -- Holomorphic on open set implies smooth over `ℝ`
  have hZ_smooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Z x₀ := by
    have hopen : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i c) :=
      isOpen_cylinderDomain T i c
    let e := chartAt ℂ x₀
    let W : Set ℂ := e.target ∩ e.symm ⁻¹' AN.cylinderDomain T.main T.negEnd T.posEnd i c
    have hW_open : IsOpen W :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hopen
    have hxW : e x₀ ∈ W := ⟨e.map_source (mem_chart_source ℂ x₀), by
      change e.symm (e x₀) ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c
      rw [e.left_inv (mem_chart_source ℂ x₀)]
      exact hx₀⟩
    have hdiffW : DifferentiableOn ℂ (Z ∘ e.symm) W := by
      intro w hw
      have hsym_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm w :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x₀) (n := ∞) w hw.1).contMDiffAt
          (e.open_target.mem_nhds hw.1) |>.mdifferentiableAt (by simp)
      have hZ_at : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z (e.symm w) :=
        (hZ_md_on (e.symm w) hw.2).mdifferentiableAt (hopen.mem_nhds hw.2)
      exact (mdifferentiableAt_iff_differentiableAt.mp (hZ_at.comp w hsym_md)).differentiableWithinAt
    have hcdW : ContDiffAt ℝ ∞ (Z ∘ e.symm) (e x₀) :=
      ((hdiffW.contDiffOn hW_open).restrict_scalars ℝ).contDiffAt (hW_open.mem_nhds hxW)
    have hcontZ : ContinuousAt Z x₀ :=
      (hZ_md_on.continuousOn.continuousAt (hopen.mem_nhds hx₀))
    rw [contMDiffAt_iff]
    refine ⟨hcontZ, ?_⟩
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
    exact hcdW
  obtain ⟨t₀, _, hev⟩ := cylinder_eventuallyEq_log T i c hc hx₀
  have hlog_cd : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / Z x₀)) (Z x₀) := by
    have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.log (w / Z x₀)) (Z x₀) := by
      have hdiv : ContDiffAt ℂ ∞ (fun w : ℂ => w / Z x₀) (Z x₀) :=
        contDiffAt_id.div_const (Z x₀)
      have hslit : Z x₀ / Z x₀ ∈ Complex.slitPlane := by
        rw [div_self (AN.Cylinder.coord_ne_zero _)]
        exact Complex.one_mem_slitPlane
      exact ContDiffAt.comp (g := Complex.log) (f := fun w : ℂ => w / Z x₀) (Z x₀)
        (Complex.contDiffAt_log hslit) hdiv
    exact h1.restrict_scalars ℝ
  have hlogZ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => Complex.log (Z y / Z x₀)) x₀ :=
    hlog_cd.contMDiffAt.comp x₀ hZ_smooth
  have him : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun y => t₀ + (Complex.log (Z y / Z x₀)).im) x₀ :=
    contMDiffAt_const.add (Complex.imCLM.contMDiff.contMDiffAt.comp x₀ hlogZ)
  have hre : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun y => (T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re) x₀ :=
    contMDiffAt_const.add (Complex.reCLM.contMDiff.contMDiffAt.comp x₀ hlogZ)
  have hc1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun y => (CircleL.proj (L := 2 * Real.pi) (t₀ + (Complex.log (Z y / Z x₀)).im))) x₀ :=
    (CircleL.contMDiff_proj _).comp x₀ him
  have hc2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun y => (CircleL.proj (L := 4) ((T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re))) x₀ :=
    (CircleL.contMDiff_proj _).comp x₀ hre
  have hprod : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y => (CircleL.proj (L := 2 * Real.pi) (t₀ + (Complex.log (Z y / Z x₀)).im),
                 CircleL.proj (L := 4) ((T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re))) x₀ := by
    have h := hc1.prod_mk hc2
    rw [← modelWithCornersSelf_prod] at h
    exact h
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  unfold cylTorus
  rw [hy]
  dsimp only [Z]
  exact Prod.ext rfl (congrArg CircleL.proj (by ring))

theorem hasMFDerivAt_cylTorus {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) (s₀ : ℝ) {x₀ : AN.RiemannSphere}
    (hx₀ : x₀ ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c) :
    let Z : AN.RiemannSphere → ℂ := fun y => (T.cylinder i c y).coord
    let L_log : ℂ →L[ℝ] ℂ :=
      ((1 : ℂ →L[ℂ] ℂ).smulRight (Z x₀)⁻¹).restrictScalars ℝ |>.comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z x₀)
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus T i c s₀) x₀
      ((Complex.imCLM.comp L_log).prod (Complex.reCLM.comp L_log)) := by
  intro Z L_log
  have hZ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z x₀ :=
    (T.cylinder_holomorphic i c hc x₀ hx₀).mdifferentiableAt
      ((isOpen_cylinderDomain T i c).mem_nhds hx₀)
  have hZ_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z x₀ := by
    have h := hZ_md.hasMFDerivAt
    refine ⟨h.1.continuousWithinAt, ?_⟩
    have h2 := h.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
    exact (h2.restrictScalars ℝ).differentiableAt.differentiableWithinAt
  have hZ_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z x₀ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z x₀) :=
    hZ_mdR.hasMFDerivAt
  have hdiv_has : HasDerivAt (fun w : ℂ => Complex.log (w / Z x₀)) (Z x₀)⁻¹ (Z x₀) := by
    have h1 : HasDerivAt (fun w : ℂ => w / Z x₀) (1 / Z x₀) (Z x₀) :=
      (hasDerivAt_id (Z x₀)).div_const (Z x₀)
    have hslit : Z x₀ / Z x₀ ∈ Complex.slitPlane := by
      rw [div_self (AN.Cylinder.coord_ne_zero _)]
      exact Complex.one_mem_slitPlane
    refine (h1.clog hslit).congr_deriv ?_
    rw [div_self (AN.Cylinder.coord_ne_zero _), div_one, one_div]
  have hlog_fderiv : HasFDerivAt (fun w : ℂ => Complex.log (w / Z x₀))
      (((1 : ℂ →L[ℂ] ℂ).smulRight (Z x₀)⁻¹).restrictScalars ℝ) (Z x₀) :=
    hdiv_has.hasFDerivAt.restrictScalars ℝ
  have hlogZ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => Complex.log (Z y / Z x₀)) x₀ L_log :=
    hlog_fderiv.hasMFDerivAt.comp x₀ hZ_has
  have him : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      (fun y => (Classical.choose (cylinder_eventuallyEq_log T i c hc hx₀)) +
        (Complex.log (Z y / Z x₀)).im) x₀ (Complex.imCLM.comp L_log) := by
    have h := (hasMFDerivAt_const (Classical.choose (cylinder_eventuallyEq_log T i c hc hx₀)) x₀).add
      ((Complex.imCLM.hasFDerivAt.hasMFDerivAt).comp x₀ hlogZ)
    simpa using h
  have hre : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      (fun y => (T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re) x₀
      (Complex.reCLM.comp L_log) := by
    have h := (hasMFDerivAt_const ((T.cylinder i c x₀).2 - s₀) x₀).add
      ((Complex.reCLM.hasFDerivAt.hasMFDerivAt).comp x₀ hlogZ)
    simpa using h
  have hc1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      (fun y => CircleL.proj (L := 2 * Real.pi)
        (Classical.choose (cylinder_eventuallyEq_log T i c hc hx₀) +
          (Complex.log (Z y / Z x₀)).im)) x₀ (Complex.imCLM.comp L_log) := by
    have h := (CircleL.hasMFDerivAt_proj (L := 2 * Real.pi) _).comp x₀ him
    simpa using h
  have hc2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      (fun y => CircleL.proj (L := 4)
        ((T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re)) x₀
      (Complex.reCLM.comp L_log) := by
    have h := (CircleL.hasMFDerivAt_proj (L := 4) _).comp x₀ hre
    simpa using h
  have hprod : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (CircleL.proj (L := 2 * Real.pi)
          (Classical.choose (cylinder_eventuallyEq_log T i c hc hx₀) +
            (Complex.log (Z y / Z x₀)).im),
        CircleL.proj (L := 4)
          ((T.cylinder i c x₀).2 - s₀ + (Complex.log (Z y / Z x₀)).re))) x₀
      ((Complex.imCLM.comp L_log).prod (Complex.reCLM.comp L_log)) :=
    hasMFDerivAt_prodMk hc1 hc2
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [(Classical.choose_spec (cylinder_eventuallyEq_log T i c hc hx₀)).2] with y hy
  unfold cylTorus
  rw [hy]
  dsimp only [Z]
  exact Prod.ext rfl (congrArg CircleL.proj (by ring))

theorem mfderiv_cylTorus_apply {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) (s₀ : ℝ) {x₀ : AN.RiemannSphere}
    (hx₀ : x₀ ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus T i c s₀) x₀ v = cylinderDifferential T i c x₀ v := by
  rw [(hasMFDerivAt_cylTorus T i c hc s₀ hx₀).mfderiv]
  let dv : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => (T.cylinder i c y).coord) x₀ v
  change ((dv * (T.cylinder i c x₀).coord⁻¹).im, (dv * (T.cylinder i c x₀).coord⁻¹).re) = _
  simp only [cylinderDifferential, div_eq_mul_inv, dv]

end CylinderTorusLift

/-! ### `floerEq_of_holomorphic`, `bubble_energy_eq`, and `lift_holomorphicOn` -/

section MainTheorems

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- `J_big`-holomorphy at a point implies `J_big (dv w) = dv (I * w)` for all `w : ℂ`. -/
theorem JBigEndo_mfderiv_all (σ : AN.FloerHamiltonianSimplex M.symp n)
    {v : ℂ → XBig X n} {U : Set ℂ} (hholo : GW.HolomorphicOn (JBigTame σ) v U)
    {z : ℂ} (hz : z ∈ U) (w : ℂ) :
    JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (Complex.I * w) := by
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z Complex.I =
      JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ)) := hholo.2 z hz
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIw : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp
  change JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z w) =
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (Complex.I * w)
  rw [hIw]
  conv_lhs => rw [hw]
  rw [map_add, _root_.map_smul, _root_.map_smul, map_add, _root_.map_smul, _root_.map_smul,
    map_add, _root_.map_smul, _root_.map_smul, h1, JBigEndo_sq]
  simp only [smul_neg, neg_smul]
  abel

/-- Recovery of smoothness and the literal `FloerEquation` from local `J_big`-holomorphy. -/
theorem floerEq_of_holomorphic_proof (σ : AN.FloerHamiltonianSimplex M.symp n)
    {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
    (i : Fin k) (c : T.Branch) (hc : T.pieceOf c = i)
    (s₀ : ℝ) (θ : TParam n) (hθ : paramMap n θ = p.line i s₀)
    (W : Set AN.RiemannSphere) (hW_open : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain T.main T.negEnd T.posEnd i c)
    (hs : ∀ x ∈ W, |(T.cylinder i c x).2 - s₀| < 1)
    (u : AN.RiemannSphere → X)
    (hholo :
      let lift : AN.RiemannSphere → XBig X n := fun x =>
        mkPoint (u x) (T.cylinder i c x).1 ((T.cylinder i c x).2 - s₀) θ
      ∀ x ∈ W, ∃ U : Set ℂ, IsOpen U ∧ chartAt ℂ x x ∈ U ∧
        U ⊆ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm '' U ⊆ W ∧
        GW.HolomorphicOn (JBigTame σ) (lift ∘ (chartAt ℂ x).symm) U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u W ∧
      ∀ x ∈ W, ∀ w : ℂ,
        floerJ σ (p.line i (T.cylinder i c x).2)
          (AN.unitCircleToAngle.symm (T.cylinder i c x).1) (u x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x w, cylinderDifferential T i c x w) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x (Complex.I * w),
          cylinderDifferential T i c x (Complex.I * w)) := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  let lift : AN.RiemannSphere → XBig X n := fun x =>
    mkPoint (u x) (T.cylinder i c x).1 ((T.cylinder i c x).2 - s₀) θ
  have hlift_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) ∞ lift W := by
    intro x hx
    obtain ⟨U, hU_open, hxU, hUtgt, _, hv_holo⟩ := hholo x hx
    have hv_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) ∞ (lift ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      (hv_holo.1 (chartAt ℂ x x) hxU).contMDiffAt (hU_open.mem_nhds hxU)
    have hch_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) x :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x) (n := ∞) x (mem_chart_source ℂ x)).contMDiffAt
        (chart_source_mem_nhds ℂ x)
    have hcomp := hv_at.comp x hch_at
    have hev : (lift ∘ (chartAt ℂ x).symm ∘ chartAt ℂ x) =ᶠ[𝓝 x] lift := by
      filter_upwards [chart_source_mem_nhds ℂ x] with y hy
      simp only [Function.comp_apply, (chartAt ℂ x).left_inv hy]
    exact (hcomp.congr_of_eventuallyEq hev.symm).contMDiffWithinAt
  have hu_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u W :=
    (projX_smooth M n).comp_contMDiffOn hlift_smooth
  refine ⟨hu_smooth, fun x hx w => ?_⟩
  obtain ⟨U, hU_open, hxU, hUtgt, _, hv_holo⟩ := hholo x hx
  have hJ_v := JBigEndo_mfderiv_all σ hv_holo hxU w
  have hv_eq : (lift ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = lift x := by
    simp [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  -- `mfderiv (lift ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = mfderiv lift x`
  have hlift_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift x :=
    (hlift_smooth x hx).contMDiffAt (hW_open.mem_nhds hx) |>.mdifferentiableAt (by simp)
  have hmf_eq : ∀ ξ : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) (lift ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ξ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift x ξ := by
    intro ξ
    have hch_symm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x).symm (chartAt ℂ x x)
        (ContinuousLinearMap.id ℝ ℂ) := by
      refine ⟨(chartAt ℂ x).continuousOn_symm.continuousAt
        (Filter.mem_of_superset (hU_open.mem_nhds hxU) hUtgt), ?_⟩
      rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
      have hfun : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x x) (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] id := by
        filter_upwards [(chartAt ℂ x).open_target.mem_nhds (hUtgt hxU)] with y hy
        simp only [writtenInExtChartAt, extChartAt, Function.comp_apply, PartialHomeomorph.extend_coe,
          PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          chartAt_self_eq, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply, id_eq]
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), (chartAt ℂ x).right_inv hy]
      exact (hasFDerivAt_id (chartAt ℂ x x)).congr_of_eventuallyEq hfun
    have hlift_at : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift ((chartAt ℂ x).symm (chartAt ℂ x x))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift x) := by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hlift_md.hasMFDerivAt
    have hcomp := hlift_at.comp (chartAt ℂ x x) hch_symm
    rw [hcomp.mfderiv]
    rfl
  rw [hmf_eq w, hmf_eq (Complex.I * w), hv_eq] at hJ_v
  -- Compute `mfderiv lift x` componentwise
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x :=
    (hu_smooth x hx).contMDiffAt (hW_open.mem_nhds hx) |>.mdifferentiableAt (by simp)
  have hT_has := (hasMFDerivAt_cylTorus T i c hc s₀ (hW_sub hx)).mdifferentiableAt.hasMFDerivAt
  let θP : ParamTorus n := (θ, fun _ => CircleL.proj 0)
  have hP_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      (fun _ : AN.RiemannSphere => θP) x 0 := hasMFDerivAt_const θP x
  have hTP_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))
      (fun y : AN.RiemannSphere => (cylTorus T i c s₀ y, θP)) x
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus T i c s₀) x).prod 0) :=
    hasMFDerivAt_prodMk hT_has hP_has
  have hlift_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift x
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x).prod
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus T i c s₀) x).prod 0)) :=
    hasMFDerivAt_prodMk hu_md.hasMFDerivAt hTP_has
  have hlift_d : ∀ ξ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) lift x ξ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x ξ, cylinderDifferential T i c x ξ, (0, 0)) := by
    intro ξ
    rw [hlift_has.mfderiv]
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x ξ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus T i c s₀) x ξ, (0, 0)) = _
    rw [mfderiv_cylTorus_apply T i c hc s₀ (hW_sub hx) ξ]
  rw [hlift_d w, hlift_d (Complex.I * w), JBigEndo_apply] at hJ_v
  have h1 := congrArg Prod.fst hJ_v
  have h2 := congrArg (fun q => q.2.1) hJ_v
  have hp_eq : paramAt (lift x) = p.line i (T.cylinder i c x).2 :=
    paramAt_mkPoint_eq_line p i (u x) (T.cylinder i c x).1 s₀ (T.cylinder i c x).2 θ hθ (hs x hx)
  have hτ_eq : timeAt (lift x) = AN.unitCircleToAngle.symm (T.cylinder i c x).1 := rfl
  refine Prod.ext ?_ ?_
  · change fiberJAt σ (lift x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x w) +
        cylinderA (fiberJAt σ (lift x)) (hamFieldAt σ (lift x)) (cylinderDifferential T i c x w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x (Complex.I * w) at h1
    unfold floerJ cylinderJ
    dsimp only
    unfold fiberJAt hamFieldAt at h1
    rw [hp_eq, hτ_eq] at h1
    exact h1
  · exact h2

/-- On a bubble branch (`c ≠ T.main i`), the `J_big`-energy of the lifted map equals the
ordinary `tameJAt`-energy of `u ∘ φ`. -/
theorem bubble_energy_eq_proof (σ : AN.FloerHamiltonianSimplex M.symp n)
    {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
    (i : Fin k) (c : T.Branch) (hc : T.pieceOf c = i) (hbub : c ≠ T.main i)
    (s₀ : ℝ) (θ : TParam n) (hθ : paramMap n θ = p.line i s₀)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (_hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U)
    (hs : ∀ z ∈ U, |(T.cylinder i c (φ z)).2 - s₀| < 1)
    (u : AN.RiemannSphere → X) (K : Set ℂ) (hKU : K ⊆ U) :
    let v : ℂ → XBig X n := fun z =>
      mkPoint (u (φ z)) (T.cylinder i c (φ z)).1 ((T.cylinder i c (φ z)).2 - s₀) θ
    GW.localEnergy (JBigTame σ) v K =
      GW.localEnergy (tameJAt σ (p.line i (T.cylinder i c (default : AN.RiemannSphere)).2))
        (u ∘ φ) K := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  intro v
  set p₀ := T.cylinder i c (default : AN.RiemannSphere)
  have hcyl_const : ∀ y : AN.RiemannSphere, T.cylinder i c y = p₀ := fun y =>
    cylinder_bubble_const T i c hc hbub y default
  have hv_const : v = fun z => mkPoint (u (φ z)) p₀.1 (p₀.2 - s₀) θ := by
    funext z; simp [v, hcyl_const (φ z)]
  have hdens : ∀ z ∈ U,
      GW.energyDensity (JBigTame σ) v z =
        GW.energyDensity (tameJAt σ (p.line i p₀.2)) (u ∘ φ) z := by
    intro z hzU
    have hs_p0 : |p₀.2 - s₀| < 1 := by
      have := hs z hzU
      rwa [hcyl_const (φ z)] at this
    have hp_eq : paramAt (v z) = p.line i p₀.2 := by
      rw [hv_const]
      exact paramAt_mkPoint_eq_line p i (u (φ z)) p₀.1 s₀ p₀.2 θ hθ hs_p0
    unfold GW.energyDensity
    change omegaBig M n (weightK σ) (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ))
        (JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ))) =
      M.symp.omega (u (φ z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ φ) z (1 : ℂ))
        ((σ.almostComplex (p.line i p₀.2)).endo (u (φ z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ φ) z (1 : ℂ)))
    by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ φ) z
    · have hv_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ φ) z).prod 0) := by
        rw [hv_const]
        exact hasMFDerivAt_prodMk hmd.hasMFDerivAt
          (hasMFDerivAt_const ((CircleL.mk p₀.1, CircleL.proj (p₀.2 - s₀)),
            (θ, fun _ => CircleL.proj 0)) z)
      rw [hv_has.mfderiv, omegaBig_JBigEndo_apply]
      let ξ : E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ φ) z (1 : ℂ)
      change M.symp.omega (v z).1 ξ (fiberJAt σ (v z) ξ) +
          M.symp.omega (v z).1 ξ (cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) (0, 0)) +
          weightK σ * (0 ^ 2 + 0 ^ 2) + ∑ _j : Fin n, (0 ^ 2 + 0 ^ 2) =
        M.symp.omega (u (φ z)) ξ ((σ.almostComplex (p.line i p₀.2)).endo (u (φ z)) ξ)
      simp only [sq, mul_zero, add_zero, Finset.sum_const_zero]
      have hcA : cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) (0, 0) = 0 := by
        simp [cylinderA]
      rw [hcA, map_zero, add_zero]
      unfold fiberJAt
      rw [hp_eq]
      rfl
    · have hv_nmd : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z := by
        intro hv_md
        have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (projX ∘ v) z :=
          ((projX_smooth M n (v z)).mdifferentiableAt (by simp)).comp z hv_md
        exact hmd hcomp
      rw [mfderiv_zero_of_not_mdifferentiableAt hv_nmd, mfderiv_zero_of_not_mdifferentiableAt hmd]
      change omegaBig M n (weightK σ) (v z) 0 (JBigEndo σ (v z) 0) =
        M.symp.omega (u (φ z)) 0 ((σ.almostComplex (p.line i p₀.2)).endo (u (φ z)) 0)
      simp [omegaBig]
  unfold GW.localEnergy
  refine MeasureTheory.lintegral_congr_ae ?_
  have hae : ∀ᵐ z ∂(volume.restrict K), z ∈ U := by
    rw [MeasureTheory.ae_iff]
    have hsub : {z | ¬ z ∈ U} = Uᶜ := rfl
    rw [hsub, Measure.restrict_apply hU.measurableSet.compl]
    have hempty : Uᶜ ∩ K = ∅ := Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_compl_left_iff_subset.mpr hKU)
    rw [hempty, measure_empty]
  filter_upwards [hae] with z hzU
  rw [hdens z hzU]

/-- Any holomorphic chart into a solved Floer trajectory lifts to a `J_big`-holomorphic map. -/
theorem lift_holomorphicOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (s₀ : ℝ) (θ : TParam n)
    (hθ : paramMap n θ = a.line.line i s₀)
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i)
    (U : Set ℂ) (hU : IsOpen U) (φ : ℂ → AN.RiemannSphere)
    (hφ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U)
    (hdom : ∀ z ∈ U, φ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c)
    (hs : ∀ z ∈ U, |(a.tree.cylinder i c (φ z)).2 - s₀| < 1) :
    let v : ℂ → XBig X n := fun z =>
      mkPoint (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
        ((a.tree.cylinder i c (φ z)).2 - s₀) θ
    GW.HolomorphicOn (JBigTame σ) v U := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  intro v
  let θP : ParamTorus n := (θ, fun _ => CircleL.proj 0)
  have hφ_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ U := by
    intro z hz
    exact (ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.contMDiffAt_real
      ((hφ z hz).contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt
  have hu_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c ∘ φ) U :=
    (a.building.map_smooth i c hc).comp hφ_real hdom
  have hT_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (cylTorus a.tree i c s₀ ∘ φ) U := by
    intro z hz
    have h1 := contMDiffAt_cylTorus a.tree i c hc s₀ (hdom z hz)
    exact (h1.comp z ((hφ_real z hz).contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt
  have hv_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) ∞ v U := by
    have hTP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) ∞
        (fun z => (cylTorus a.tree i c s₀ (φ z), θP)) U := by
      have h := hT_smooth.prod_mk
        (contMDiffOn_const (I' := 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))) (c := θP))
      rw [← modelWithCornersSelf_prod] at h
      exact h
    have h := hu_smooth.prod_mk hTP
    rw [← modelWithCornersSelf_prod] at h
    exact h
  refine ⟨hv_smooth, fun z hz => ?_⟩
  have hφ_mdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z :=
    ((hφ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hφ_mdR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :=
    ((hφ_real z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z) :=
    ((a.building.map_smooth i c hc (φ z) (hdom z hz)).contMDiffAt
      ((isOpen_cylinderDomain a.tree i c).mem_nhds (hdom z hz))).mdifferentiableAt (by simp)
  have hT_has := (hasMFDerivAt_cylTorus a.tree i c hc s₀ (hdom z hz)).mdifferentiableAt.hasMFDerivAt
  have huφ_has := hu_md.hasMFDerivAt.comp z hφ_mdR.hasMFDerivAt
  have hTφ_has := hT_has.comp z hφ_mdR.hasMFDerivAt
  have hP_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fun _ : ℂ => θP) z 0 :=
    hasMFDerivAt_const θP z
  have hv_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z
      (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)).prod
        (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus a.tree i c s₀) (φ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)).prod 0)) :=
    hasMFDerivAt_prodMk huφ_has (hasMFDerivAt_prodMk hTφ_has hP_has)
  set w : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (1 : ℂ)
  have hφI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z Complex.I = Complex.I * w := by
    have h := ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.mfderiv_real_I hφ_mdC (1 : ℂ)
    simpa [w] using h
  have hv_d : ∀ ξ : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z ξ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z ξ),
       cylinderDifferential a.tree i c (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z ξ), (0, 0)) := by
    intro ξ
    rw [hv_has.mfderiv]
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z ξ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (cylTorus a.tree i c s₀) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z ξ),
      (0, 0)) = _
    rw [mfderiv_cylTorus_apply a.tree i c hc s₀ (hdom z hz)]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z Complex.I =
    JBigEndo σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EBig E n) v z (1 : ℂ))
  rw [hv_d Complex.I, hv_d (1 : ℂ), hφI, JBigEndo_apply]
  have heq := a.equation i c hc (φ z) (hdom z hz) w
  have hp_eq : paramAt (v z) = a.line.line i (a.tree.cylinder i c (φ z)).2 :=
    paramAt_mkPoint_eq_line a.line i (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
      s₀ (a.tree.cylinder i c (φ z)).2 θ hθ (hs z hz)
  have hτ_eq : timeAt (v z) = AN.unitCircleToAngle.symm (a.tree.cylinder i c (φ z)).1 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ (by simp))
  · have h1 := (congrArg Prod.fst heq).symm
    change _ = fiberJAt σ (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.building.map i c) (φ z) w) +
      cylinderA (fiberJAt σ (v z)) (hamFieldAt σ (v z)) (cylinderDifferential a.tree i c (φ z) w)
    unfold fiberJAt hamFieldAt
    rw [hp_eq, hτ_eq]
    exact h1
  · exact (congrArg Prod.snd heq).symm

end MainTheorems

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
end
