import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Cube

/-! The symplectic form and the almost complex structure read in charts, with bounds that are
uniform over a finite family of charts. -/

noncomputable section
open Set Metric Filter
open ImplicitAtlas.Full.AN
open scoped ContDiff Manifold Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  (σ : SymplecticStructure 𝓘(ℝ, E) X) (A : AlmostComplexStructure 𝓘(ℝ, E) X)

/-- A bilinear-map valued form is closed when its coefficients are. -/
theorem closedTwoForm_of_coords {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {β : F → F →L[ℝ] F →L[ℝ] ℝ} {g : F → F → F → ℝ} {U : Set F}
    (hU : IsOpen U) (heq : ∀ z u w, β z u w = g z u w)
    (hsm : ∀ u w, ContDiffOn ℝ ∞ (fun z => g z u w) U)
    (hskew : ∀ y u w, g y u w = -g y w u)
    (hclosed : ∀ y ∈ U, ∀ u v w, extDeriv U g y u v w = 0) : ClosedTwoForm β U := by
  have e : g = fun z u w => β z u w :=
    funext fun z => funext fun u => funext fun w => (heq z u w).symm
  subst e
  have hsmβ : ContDiffOn ℝ ∞ β U :=
    contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => hsm u w
  refine ⟨hU, hsmβ, fun y _ v w => hskew y v w, fun y hy u v w => ?_⟩
  have hd : DifferentiableAt ℝ β y :=
    (hsmβ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have key : ∀ a b c : F, fderivWithin ℝ (fun z => β z b c) U y a = fderiv ℝ β y a b c := by
    intro a b c
    have h1 : DifferentiableAt ℝ (fun z => β z b) y := hd.clm_apply (differentiableAt_const b)
    rw [fderivWithin_of_isOpen hU hy, fderiv_clm_apply h1 (differentiableAt_const c),
      fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  have hc := hclosed y hy u v w
  simp only [extDeriv, key] at hc
  exact hc

/-- The two-form of the chart at `x`, as a bilinear map. -/
def formLin (x : X) (z : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (chartTwoForm 𝓘(ℝ, E) X σ.omega x z)
    (fun u u' w => by
      simp only [chartTwoForm]
      erw [map_add, map_add, LinearMap.add_apply])
    (fun c u w => by
      simp only [chartTwoForm]
      erw [map_smul, map_smul, LinearMap.smul_apply])
    (fun u w w' => by
      simp only [chartTwoForm]
      erw [map_add, map_add])
    (fun c u w => by
      simp only [chartTwoForm]
      erw [map_smul, map_smul])

/-- The two-form of the chart at `x`, as a continuous bilinear map. -/
def formCLM (x : X) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      formLin σ x z)

theorem formCLM_apply (x : X) (z u w : E) :
    formCLM σ x z u w = chartTwoForm 𝓘(ℝ, E) X σ.omega x z u w := rfl

attribute [local irreducible] formCLM

theorem extChartAt_self_target (x : X) :
    (extChartAt 𝓘(ℝ, E) x).target = (chartAt E x).target := by
  simp [extChartAt, PartialHomeomorph.extend]

theorem closedTwoForm_formCLM (x : X) : ClosedTwoForm (formCLM σ x) (chartAt E x).target := by
  have ht := extChartAt_self_target (E := E) x
  refine closedTwoForm_of_coords (g := chartTwoForm 𝓘(ℝ, E) X σ.omega x) (chartAt E x).open_target
    (formCLM_apply σ x) (fun u w => ?_) (fun y u w => σ.skew _ _ _) (fun y hy u v w => ?_)
  · have h := σ.smooth x u w
    rwa [ht] at h
  · have h := σ.closed x y (by rwa [ht]) u v w
    rwa [ht] at h

/-- The pull-back of the symplectic form along a map into the target. -/
def mpull {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (w : P → X) (a b p : P) : ℝ :=
  σ.omega (w p) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) w p a) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) w p b)

theorem mdifferentiableAt_chartAt {x q : X} (hq : q ∈ (chartAt E x).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) q :=
  ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds hq)).mdifferentiableAt (by norm_num)

theorem mdifferentiableAt_chartAt_symm {x : X} {y : E} (hy : y ∈ (chartAt E x).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y :=
  ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E x).open_target.mem_nhds hy)).mdifferentiableAt (by norm_num)

/-- The derivative of the chart, as a map of the model space. -/
def dchart (x q : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) q

/-- The derivative of the inverse chart. -/
def dsymm (x : X) (y : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm y

theorem dsymm_dchart {x q : X} (hq : q ∈ (chartAt E x).source) (v : E) :
    dsymm x (chartAt E x q) (dchart x q v) = v := by
  have h1 := mdifferentiableAt_chartAt (E := E) hq
  have h2 := mdifferentiableAt_chartAt_symm (E := E) ((chartAt E x).map_source hq)
  have h := mfderiv_comp q h2 h1
  have e : ((chartAt E x).symm ∘ (chartAt E x)) =ᶠ[𝓝 q] id := by
    filter_upwards [(chartAt E x).open_source.mem_nhds hq] with z hz
    exact (chartAt E x).left_inv hz
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem dchart_dsymm {x : X} {y : E} (hy : y ∈ (chartAt E x).target) (v : E) :
    dchart x ((chartAt E x).symm y) (dsymm x y v) = v := by
  have hq := (chartAt E x).map_target hy
  have h1 := mdifferentiableAt_chartAt (E := E) hq
  have h2 := mdifferentiableAt_chartAt_symm (E := E) hy
  have h := mfderiv_comp y h1 h2
  have e : ((chartAt E x) ∘ (chartAt E x).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
    exact (chartAt E x).right_inv hz
  rw [e.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The chart form in terms of the form on the target. -/
theorem formCLM_eq (x : X) {y : E} (hy : y ∈ (chartAt E x).target) (a b : E) :
    formCLM σ x y a b = σ.omega ((chartAt E x).symm y) (dsymm x y a) (dsymm x y b) := by
  have ht := extChartAt_self_target (E := E) x
  have hs : ⇑(extChartAt 𝓘(ℝ, E) x).symm = (chartAt E x).symm := by
    funext z
    simp [extChartAt, PartialHomeomorph.extend]
  rw [formCLM_apply]
  simp only [chartTwoForm, hs, ht]
  rw [mfderivWithin_of_isOpen (chartAt E x).open_target hy]
  rfl

theorem omega_congr_point {q q' : X} (h : q = q') (a b : E) :
    σ.omega q a b = σ.omega q' a b := by
  subst h
  rfl

/-- The pull-back computed in a chart. -/
theorem formCLM_pull {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : P → X} {p : P}
    {x : X} (hw : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, E) w p) (hp : w p ∈ (chartAt E x).source)
    (a b : P) :
    pull (formCLM σ x) (chartAt E x ∘ w) a b p = mpull σ w a b p := by
  have h1 := mdifferentiableAt_chartAt (E := E) hp
  have hd : ∀ c : P, fderiv ℝ (chartAt E x ∘ w) p c =
      dchart x (w p) (show E from mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) w p c) := by
    intro c
    rw [← mfderiv_eq_fderiv, mfderiv_comp p h1 hw]
    rfl
  have key : ∀ c : P, dsymm x ((chartAt E x ∘ w) p) (fderiv ℝ (chartAt E x ∘ w) p c) =
      (show E from mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) w p c) := fun c => by
    rw [hd c]
    exact dsymm_dchart hp _
  unfold pull mpull
  refine (formCLM_eq σ x (y := (chartAt E x ∘ w) p) ((chartAt E x).map_source hp) _ _).trans ?_
  rw [key a, key b]
  exact omega_congr_point σ ((chartAt E x).left_inv hp) _ _

/-- The almost complex structure read in the chart at `x`. -/
def jCoord (x : X) (y v : E) : E :=
  dchart x ((chartAt E x).symm y) (A.endo ((chartAt E x).symm y) (dsymm x y v))

theorem jCoord_smul (x : X) (y v : E) (c : ℝ) : jCoord A x y (c • v) = c • jCoord A x y v := by
  unfold jCoord
  rw [map_smul]
  erw [map_smul, map_smul]

theorem continuousOn_jCoord
    (hA : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, A.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (x : X) :
    ContinuousOn (fun p : E × E => jCoord A x p.1 p.2) ((chartAt E x).target ×ˢ univ) := by
  set φ := chartAt E x with hφ
  have hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := contMDiffOn_chart_symm
  have hφc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := contMDiffOn_chart
  have h1 := hψ.continuousOn_tangentMapWithin (by norm_cast) φ.open_target.uniqueMDiffOn
  have h3 := hφc.continuousOn_tangentMapWithin (by norm_cast) φ.open_source.uniqueMDiffOn
  set h := tangentBundleModelSpaceHomeomorph (H := E) 𝓘(ℝ, E) with hh
  have hin : ContinuousOn (fun p : E × E => tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target
      (h.symm p)) (φ.target ×ˢ univ) :=
    h1.comp h.symm.continuous.continuousOn (fun p hp => hp.1)
  have hmid := hA.continuous.comp_continuousOn hin
  have hout := h3.comp hmid (fun p hp => φ.map_target hp.1)
  have hfin := (continuous_snd.comp h.continuous).comp_continuousOn hout
  refine hfin.congr fun p hp => ?_
  have e1 : tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target (h.symm p) =
      ⟨φ.symm p.1, dsymm x p.1 p.2⟩ := by
    have : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm φ.target p.1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.1 := mfderivWithin_of_isOpen φ.open_target hp.1
    simp only [tangentMapWithin, dsymm, ← hφ]
    exact congrArg (Bundle.TotalSpace.mk (φ.symm p.1)) (DFunLike.congr_fun this p.2)
  have e3 : ∀ q ∈ φ.source, ∀ v : E,
      (h (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ φ.source ⟨q, v⟩)).2 = dchart x q v := by
    intro q hq v
    have : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ φ.source q =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q := mfderivWithin_of_isOpen φ.open_source hq
    exact DFunLike.congr_fun this v
  exact ((e3 _ (φ.map_target hp.1)
    (A.endo (φ.symm p.1) (dsymm x p.1 p.2))).symm).trans
    (congrArg (fun z : TangentBundle 𝓘(ℝ, E) X =>
      (h (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ φ.source ⟨z.1, A.endo z.1 z.2⟩)).2) e1.symm)

/-- Bounds for the form and the almost complex structure on a compact part of a chart. -/
theorem chart_bounds (htame : σ.IsTamedBy A)
    (hA : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, A.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (x : X) {N : Set E} (hN : IsCompact N) (hNt : N ⊆ (chartAt E x).target) :
    ∃ B c L : ℝ, 0 < B ∧ 0 < c ∧ 0 < L ∧ ∀ y ∈ N, ‖formCLM σ x y‖ ≤ B ∧
      ∀ v : E, c * ‖v‖ ^ 2 ≤ formCLM σ x y v (jCoord A x y v) ∧ ‖jCoord A x y v‖ ≤ L * ‖v‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hF := (closedTwoForm_formCLM σ x).smooth.continuousOn.mono hNt
  have hC : IsCompact (N ×ˢ sphere (0 : E) 1) := hN.prod (isCompact_sphere 0 1)
  have hsub : N ×ˢ sphere (0 : E) 1 ⊆ (chartAt E x).target ×ˢ univ :=
    fun p hp => ⟨hNt hp.1, mem_univ _⟩
  have hJ : ContinuousOn (fun p : E × E => jCoord A x p.1 p.2) (N ×ˢ sphere (0 : E) 1) :=
    (continuousOn_jCoord A hA x).mono hsub
  have hQ : ContinuousOn (fun p : E × E => formCLM σ x p.1 p.2 (jCoord A x p.1 p.2))
      (N ×ˢ sphere (0 : E) 1) :=
    ((hF.comp continuousOn_fst (fun p hp => hp.1)).clm_apply continuousOn_snd).clm_apply hJ
  have hpos : ∀ p ∈ N ×ˢ sphere (0 : E) 1, 0 < formCLM σ x p.1 p.2 (jCoord A x p.1 p.2) := by
    intro p hp
    have hy := hNt hp.1
    have hv : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩
    have hne : dsymm x p.1 p.2 ≠ 0 := by
      intro h
      apply hv
      have := dchart_dsymm (E := E) hy p.2
      rw [h, map_zero] at this
      exact this.symm
    have h := htame ((chartAt E x).symm p.1) (dsymm x p.1 p.2) hne
    have e : dsymm x p.1 (jCoord A x p.1 p.2) =
        A.endo ((chartAt E x).symm p.1) (dsymm x p.1 p.2) := by
      have h2 := dsymm_dchart (E := E) ((chartAt E x).map_target hy)
        (show E from A.endo ((chartAt E x).symm p.1) (dsymm x p.1 p.2))
      rwa [(chartAt E x).right_inv hy] at h2
    rw [formCLM_eq σ x hy, e]
    exact h
  obtain ⟨B, hB⟩ := hN.exists_bound_of_continuousOn (f := formCLM σ x) hF
  obtain ⟨L, hL⟩ := hC.exists_bound_of_continuousOn hJ
  obtain ⟨c, hc, hcQ⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ N ×ˢ sphere (0 : E) 1,
      c ≤ formCLM σ x p.1 p.2 (jCoord A x p.1 p.2) := by
    rcases (N ×ˢ sphere (0 : E) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact hp.elim⟩
    · obtain ⟨p0, hp0, hmin⟩ := hC.exists_isMinOn h hQ
      exact ⟨_, hpos p0 hp0, fun p hp => hmin hp⟩
  refine ⟨max B 1, c, max L 1, lt_max_of_lt_right one_pos, hc, lt_max_of_lt_right one_pos,
    fun y hy => ⟨(hB y hy).trans (le_max_left _ _), fun v => ?_⟩⟩
  rcases eq_or_ne v 0 with hv | hv
  · subst hv
    have h0 : jCoord A x y 0 = 0 := by
      have := jCoord_smul A x y 0 0
      simpa using this
    simp [h0]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v with hu
  have huv : v = ‖v‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hus : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hJv : jCoord A x y v = ‖v‖ • jCoord A x y u := by
    rw [← jCoord_smul, ← huv]
  have hfv : formCLM σ x y v (jCoord A x y v) =
      ‖v‖ ^ 2 * formCLM σ x y u (jCoord A x y u) := by
    rw [hJv]
    conv_lhs => arg 1; arg 2; rw [huv]
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, pow_two]
    ring
  constructor
  · rw [hfv, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hcQ (y, u) ⟨hy, hus⟩) (sq_nonneg _)
  · rw [hJv, norm_smul, norm_norm, mul_comm (max L 1)]
    exact mul_le_mul_of_nonneg_left ((hL (y, u) ⟨hy, hus⟩).trans (le_max_left _ _))
      (norm_nonneg _)

/-- A finite family of charts with uniform constants. -/
structure ChartData (ρ ρ' B c L : ℝ) (pts : Finset X) (K : X → Set X) : Prop where
  posρ' : 0 < ρ'
  le : ρ' ≤ ρ
  posB : 0 < B
  posc : 0 < c
  posL : 0 < L
  cover : ∀ q : X, ∃ i ∈ pts, q ∈ interior (K i)
  compactK : ∀ i ∈ pts, IsCompact (K i)
  source : ∀ i ∈ pts, K i ⊆ (chartAt E i).source
  ball : ∀ i ∈ pts, ∀ p ∈ K i, closedBall (chartAt E i p) ρ ⊆ (chartAt E i).target
  bound : ∀ i ∈ pts, ∀ p ∈ K i, ∀ y ∈ closedBall (chartAt E i p) ρ, ‖formCLM σ i y‖ ≤ B ∧
    ∀ v : E, c * ‖v‖ ^ 2 ≤ formCLM σ i y v (jCoord A i y v) ∧ ‖jCoord A i y v‖ ≤ L * ‖v‖
  trans : ∀ i ∈ pts, ∀ j ∈ pts, ∀ p ∈ K i, p ∈ K j → ∀ y, dist y (chartAt E i p) < ρ' →
    y ∈ (chartAt E i).target ∧ (chartAt E i).symm y ∈ (chartAt E j).source ∧
      dist (chartAt E j ((chartAt E i).symm y)) (chartAt E j p) < ρ

theorem exists_chartData [CompactSpace X] [T2Space X] (htame : σ.IsTamedBy A)
    (hA : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, A.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))) :
    ∃ (ρ ρ' B c L : ℝ) (pts : Finset X) (K : X → Set X), ChartData σ A ρ ρ' B c L pts K := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : ∀ x : X, ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ K ⊆ (chartAt E x).source :=
    fun x => exists_compact_subset (chartAt E x).open_source (mem_chart_source E x)
  choose K hKc hKx hKs using hK
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun q _ => mem_iUnion.2 ⟨q, hKx q⟩)
  have himg : ∀ i, IsCompact (chartAt E i '' K i) := fun i =>
    (hKc i).image_of_continuousOn ((chartAt E i).continuousOn.mono (hKs i))
  have hsub : ∀ i, chartAt E i '' K i ⊆ (chartAt E i).target := fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact (chartAt E i).map_source (hKs i hp)
  have hρ : ∀ i, ∃ d : ℝ, 0 < d ∧ cthickening d (chartAt E i '' K i) ⊆ (chartAt E i).target :=
    fun i => (himg i).exists_cthickening_subset_open (chartAt E i).open_target (hsub i)
  choose d hd hdt using hρ
  obtain ⟨ρ, hρ, hρd⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ pts, ρ ≤ d i := by
    clear hpts
    induction pts using Finset.cons_induction with
    | empty => exact ⟨1, one_pos, by simp⟩
    | cons a s _ ih =>
      obtain ⟨r, hr, h⟩ := ih
      refine ⟨min r (d a), lt_min hr (hd a), fun i hi => ?_⟩
      rcases Finset.mem_cons.1 hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  have hNt : ∀ i ∈ pts, cthickening ρ (chartAt E i '' K i) ⊆ (chartAt E i).target := fun i hi =>
    (cthickening_mono (hρd i hi) _).trans (hdt i)
  have hb : ∀ i : X, ∃ B c L : ℝ, 0 < B ∧ 0 < c ∧ 0 < L ∧ (i ∈ pts →
      ∀ y ∈ cthickening ρ (chartAt E i '' K i), ‖formCLM σ i y‖ ≤ B ∧
        ∀ v : E, c * ‖v‖ ^ 2 ≤ formCLM σ i y v (jCoord A i y v) ∧
          ‖jCoord A i y v‖ ≤ L * ‖v‖) := by
    intro i
    by_cases hi : i ∈ pts
    · obtain ⟨B, c, L, hB, hc, hL, h⟩ := chart_bounds σ A htame hA i
        ((himg i).cthickening (r := ρ)) (hNt i hi)
      exact ⟨B, c, L, hB, hc, hL, fun _ => h⟩
    · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun h => absurd h hi⟩
  choose B c L hB hc hL hbd using hb
  obtain ⟨B₀, c₀, L₀, hB₀, hc₀, hL₀, hle⟩ : ∃ B₀ c₀ L₀ : ℝ, 0 < B₀ ∧ 0 < c₀ ∧ 0 < L₀ ∧
      ∀ i ∈ pts, B i ≤ B₀ ∧ c₀ ≤ c i ∧ L i ≤ L₀ := by
    clear hpts hρd hNt hbd
    induction pts using Finset.cons_induction with
    | empty => exact ⟨1, 1, 1, one_pos, one_pos, one_pos, by simp⟩
    | cons a s _ ih =>
      obtain ⟨B₀, c₀, L₀, h1, h2, h3, h⟩ := ih
      refine ⟨max B₀ (B a), min c₀ (c a), max L₀ (L a), lt_max_of_lt_left h1,
        lt_min h2 (hc a), lt_max_of_lt_left h3, fun i hi => ?_⟩
      rcases Finset.mem_cons.1 hi with rfl | hi
      · exact ⟨le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(h i hi).1.trans (le_max_left _ _), (min_le_left _ _).trans (h i hi).2.1,
          (h i hi).2.2.trans (le_max_left _ _)⟩
  -- transitions
  have htr : ∀ ij : X × X, ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K ij.1, p ∈ K ij.2 → ∀ y,
      dist y (chartAt E ij.1 p) < δ → y ∈ (chartAt E ij.1).target ∧
        (chartAt E ij.1).symm y ∈ (chartAt E ij.2).source ∧
        dist (chartAt E ij.2 ((chartAt E ij.1).symm y)) (chartAt E ij.2 p) < ρ := by
    rintro ⟨i, j⟩
    set φ := chartAt E i
    set ψ := chartAt E j
    set O : Set E := φ.target ∩ φ.symm ⁻¹' ψ.source with hO
    have hOo : IsOpen O := φ.isOpen_inter_preimage_symm ψ.open_source
    have hτ : ContinuousOn (fun y => ψ (φ.symm y)) O :=
      ψ.continuousOn.comp (φ.continuousOn_symm.mono inter_subset_left) (fun y hy => hy.2)
    set W : Set (E × E) := (O ×ˢ O) ∩
      (fun p => dist (ψ (φ.symm p.1)) (ψ (φ.symm p.2))) ⁻¹' Iio ρ with hW
    have hWo : IsOpen W := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (hOo.prod hOo) isOpen_Iio
      have h1 : ContinuousOn (fun p : E × E => ψ (φ.symm p.1)) (O ×ˢ O) :=
        hτ.comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : E × E => ψ (φ.symm p.2)) (O ×ˢ O) :=
        hτ.comp continuousOn_snd (fun p hp => hp.2)
      exact continuous_dist.comp_continuousOn (h1.prod h2)
    have hD : IsCompact ((fun p => (φ p, φ p)) '' (K i ∩ K j)) := by
      refine ((hKc i).inter (hKc j)).image_of_continuousOn ?_
      have h := φ.continuousOn.mono (inter_subset_left.trans (hKs i) : K i ∩ K j ⊆ φ.source)
      exact h.prod h
    have hDW : (fun p => (φ p, φ p)) '' (K i ∩ K j) ⊆ W := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : p ∈ φ.source := hKs i hp.1
      have h2 : φ p ∈ O := by
        refine ⟨φ.map_source h1, ?_⟩
        show φ.symm (φ p) ∈ ψ.source
        rw [φ.left_inv h1]
        exact hKs j hp.2
      exact ⟨⟨h2, h2⟩, by simpa using hρ⟩
    obtain ⟨δ, hδ, hsubW⟩ := hD.exists_thickening_subset_open hWo hDW
    refine ⟨δ, hδ, fun p hp hpj y hy => ?_⟩
    have h1 : p ∈ φ.source := hKs i hp
    have hm : (y, φ p) ∈ W := by
      apply hsubW
      refine mem_thickening_iff.2 ⟨(φ p, φ p), ⟨p, ⟨hp, hpj⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self]
      exact max_lt hy hδ
    refine ⟨hm.1.1.1, hm.1.1.2, ?_⟩
    have h := hm.2
    simp only [mem_preimage, mem_Iio] at h
    rwa [φ.left_inv h1] at h
  choose δ hδ htr using htr
  obtain ⟨ρ', hρ', hρ'ρ, hρ'δ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ ij ∈ pts ×ˢ pts, r ≤ δ ij := by
    have : ∀ s : Finset (X × X), ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ ij ∈ s, r ≤ δ ij := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact ⟨ρ, hρ, le_rfl, by simp⟩
      | cons a s _ ih =>
        obtain ⟨r, hr, hrρ, h⟩ := ih
        refine ⟨min r (δ a), lt_min hr (hδ a), (min_le_left _ _).trans hrρ, fun i hi => ?_⟩
        rcases Finset.mem_cons.1 hi with rfl | hi
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h i hi)
    exact this _
  have hmem : ∀ i, ∀ p ∈ K i, closedBall (chartAt E i p) ρ ⊆
      cthickening ρ (chartAt E i '' K i) := fun i p hp =>
    closedBall_subset_cthickening (mem_image_of_mem _ hp) ρ
  refine ⟨ρ, ρ', B₀, c₀, L₀, pts, K, ⟨hρ', hρ'ρ, hB₀, hc₀, hL₀, fun q => ?_, fun i _ => hKc i,
    fun i _ => hKs i, fun i hi p hp => (hmem i p hp).trans (hNt i hi), fun i hi p hp y hy => ?_,
    fun i hi j hj p hp hpj y hy => ?_⟩⟩
  · simpa using hpts (mem_univ q)
  · obtain ⟨hb1, hb2⟩ := hbd i hi y (hmem i p hp hy)
    refine ⟨hb1.trans (hle i hi).1, fun v => ⟨?_, ?_⟩⟩
    · exact (mul_le_mul_of_nonneg_right (hle i hi).2.1 (sq_nonneg _)).trans (hb2 v).1
    · exact (hb2 v).2.trans (mul_le_mul_of_nonneg_right (hle i hi).2.2 (norm_nonneg _))
  · exact htr (i, j) p hp hpj y
      (hy.trans_le (hρ'δ (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)))

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

end
