import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Local.Basic

/-!
# Extraction of the meromorphic lift from a Schiffer atlas

Given a holomorphic lift `ξ` of a base tangent vector `v` along the central fibre of a family
carrying a `SchifferAtlas`, we build the coefficient `η` of a vector field on the normalization of
the central curve.  On the outer region it is the derivative of `outerMap` along `ξ`; on the `i`-th
inner disc it is the derivative of `innerMap i` along `ξ` plus the principal part `v i / (z - c i)`.
The two agree on overlaps because the transition identity `z_out = z_in + t_i / z_in` can be
differentiated at `t = 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

section Calculus

private lemma mfderiv_eq_fderiv_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] {f : T → ℂ} {q : T}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q) (u : E) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q u : ℂ) =
      fderiv ℂ (fun w => f ((chartAt E q).symm w)) (chartAt E q q) u := by
  rw [hf.mfderiv]
  simp [writtenInExtChartAt, extChartAt, Function.comp_def]
  rfl

private lemma differentiableAt_comp_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T]
    {f : T → ℂ} {q : T} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q) :
    DifferentiableAt ℂ (fun w => f ((chartAt E q).symm w)) (chartAt E q q) := by
  have hk : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E q).symm (chartAt E q q) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas E q) (mem_chart_target E q)
  have hq : (chartAt E q).symm (chartAt E q q) = q := (chartAt E q).left_inv (mem_chart_source E q)
  have hf' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ((chartAt E q).symm (chartAt E q q)) := by
    rw [hq]; exact hf
  exact mdifferentiableAt_iff_differentiableAt.mp (hf'.comp (chartAt E q q) hk)

end Calculus

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

private lemma analyticAt_transition (a a' : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    (ha' : y ∈ (chartAt ℂ a').source) :
    AnalyticAt ℂ (fun w => chartAt ℂ a' ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a')
      ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]
    exact (contMDiffOn_chart (x := a')).contMDiffAt ((chartAt ℂ a').open_source.mem_nhds ha')
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

private lemma analyticAt_comp_chart_symm {f : M → ℂ} (a : M) {y : M}
    (ha : y ∈ (chartAt ℂ a).source) (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f y) :
    AnalyticAt ℂ (fun w => f ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]; exact hf
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
private lemma eventually_symm_mem (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) {U : Set M}
    (hU : IsOpen U) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 (chartAt ℂ a y), z ∈ (chartAt ℂ a).target ∧ (chartAt ℂ a).symm z ∈ U := by
  have ht : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
  refine Filter.Eventually.and ((chartAt ℂ a).open_target.mem_nhds ht) ?_
  apply ((chartAt ℂ a).continuousAt_symm ht).preimage_mem_nhds
  rw [(chartAt ℂ a).left_inv ha]
  exact hU.mem_nhds hy

private lemma chartFactor_change (a x : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    (hx : y ∈ (chartAt ℂ x).source) :
    chartFactor M a (chartAt ℂ a y) =
      deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y) *
        chartFactor M x (chartAt ℂ x y) := by
  have hy := mem_chart_source ℂ y
  have hla : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
  have hlx : (chartAt ℂ x).symm (chartAt ℂ x y) = y := (chartAt ℂ x).left_inv hx
  have h1 : HasDerivAt (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))
      (deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) (chartAt ℂ a y) :=
    (analyticAt_transition a x ha hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w => chartAt ℂ y ((chartAt ℂ x).symm w))
      (deriv (fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) (chartAt ℂ x y))
      ((fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) := by
    show HasDerivAt _ _ (chartAt ℂ x ((chartAt ℂ a).symm (chartAt ℂ a y)))
    rw [hla]
    exact (analyticAt_transition x y hx hy).differentiableAt.hasDerivAt
  have hc := HasDerivAt.comp (chartAt ℂ a y) h2 h1
  have heq : (fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) =ᶠ[𝓝 (chartAt ℂ a y)]
      ((fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) ∘
        (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))) := by
    filter_upwards [eventually_symm_mem a ha (chartAt ℂ x).open_source hx] with w hw
    show _ = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x ((chartAt ℂ a).symm w)))
    rw [(chartAt ℂ x).left_inv hw.2]
  have h := (hc.congr_of_eventuallyEq heq).deriv
  unfold chartFactor
  rw [hla, hlx, h, mul_comm]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
private lemma chartFactor_self (y : M) : chartFactor M y (chartAt ℂ y y) = 1 := by
  have h1 : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h2 : (fun w => chartAt ℂ y ((chartAt ℂ y).symm w)) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
    exact (chartAt ℂ y).right_inv hw
  unfold chartFactor
  rw [h1, h2.deriv_eq, deriv_id]

private lemma deriv_mul_chartFactor (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) *
      chartFactor M a (chartAt ℂ a y) = 1 := by
  have h := chartFactor_change y a (mem_chart_source ℂ y) ha
  rw [chartFactor_self] at h
  exact h.symm

private lemma chartFactor_ne_zero (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    chartFactor M a (chartAt ℂ a y) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (deriv_mul_chartFactor a ha)

private lemma mfderiv_chart_mul (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) y u) *
      chartFactor M a (chartAt ℂ a y) = u := by
  have hd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) y :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ a) ha
  rw [mfderiv_eq_fderiv_chart hd]
  have hu : fderiv ℂ (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) u =
      u * deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) := by
    have h1 : u = u • (1 : ℂ) := by simp
    rw [← fderiv_deriv]
    nth_rewrite 1 [h1]
    rw [map_smul, smul_eq_mul]
  rw [hu, mul_assoc, deriv_mul_chartFactor a ha, mul_one]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
private lemma contMDiffAt_mfderiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T]
    {Ξ : M → TangentBundle 𝓘(ℂ, E) T}
    (hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω Ξ)
    {φ : T → ℂ} {U : Set T} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ U)
    {y : M} (hy : (Ξ y).proj ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y).proj (Ξ y).snd : ℂ)) y := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ω) (by simp) hU.uniqueMDiffOn
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E) T → T) :=
    FiberBundle.continuous_proj _ _
  have h2 := (h1.contMDiffAt ((hU.preimage hπ).mem_nhds hy)).comp y (hΞ y)
  have h3 := ((Bundle.contMDiffAt_totalSpace _ _).mp h2).2
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y' in 𝓝 y, (Ξ y').proj ∈ U :=
    (hπ.comp hΞ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  filter_upwards [hev] with y' hy'
  show (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y').proj (Ξ y').snd) = _
  rw [← mfderivWithin_of_isOpen hU hy']
  simp [TangentBundle.trivializationAt_apply, tangentMapWithin, mfld_simps]

end Surface

theorem extractSchifferLift :
    ∀ (g n : ℕ) (A : StableMarked g n) (p : Fin (3*g+n-3) → A.val.curve.N)
      (F : CurveFamilyData g n) (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val),
    SchifferAtlas A p F b e → ∀ (v : BaseModel g n)
      (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
        ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
          (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
            TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
        (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') →
        (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν z).val (ξ z)) = v) →
        (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
          ξ z = (show TotalModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) →
        ∃ η : A.val.curve.N → ℂ,
          (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ,
      AnalyticAt ℂ h (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x),
        η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
      ((∃ j : Fin n, A.val.curve.ν x = A.val.mark j) → h (chartAt ℂ x x) = 0)) ∧
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
        η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
        v i / (z - chartAt ℂ (p i) (p i)) + h z) := by
  intro g n A p F b e S v ξ hξ _ hproj hmark
  classical
  let L : A.val.curve.N → (F.geom.norm b).surface.carrier := fun y => F.norm b (e.lift.symm y)
  have hL : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L := (F.norm b).contMDiff.comp e.lift.symm.contMDiff
  let Ξ : A.val.curve.N → TangentBundle 𝓘(ℂ, TotalModel g n) F.T :=
    fun y => ⟨((F.geom.norm b).ν (L y)).val, ξ (L y)⟩
  have hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω Ξ := hξ.comp hL
  let D : (F.T → ℂ) → A.val.curve.N → ℂ := fun φ y =>
    (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ (Ξ y).proj (Ξ y).snd : ℂ)
  let Do : A.val.curve.N → ℂ := fun y =>
    (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) S.outerMap (Ξ y).proj (Ξ y).snd : ℂ)
  let c : Fin (3*g+n-3) → ℂ := fun i => chartAt ℂ (p i) (p i)
  let inn : Fin (3*g+n-3) → A.val.curve.N → ℂ := fun i y =>
    chartFactor A.val.curve.N (p i) (chartAt ℂ (p i) y) *
      (D (S.innerMap i) y + v i / (chartAt ℂ (p i) y - c i))
  let η : A.val.curve.N → ℂ := fun y =>
    if y ∈ S.outerDomain then Do y
    else if h : ∃ i, y ∈ S.innerDomain i then inn h.choose y else 0
  have hout : ∀ y ∈ S.outerDomain, MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
      S.outerMap (Ξ y).proj := fun y hy =>
    (S.outer_hol.contMDiffAt
      (S.outerOpen_open.mem_nhds (S.outer_central y hy).1)).mdifferentiableAt le_top
  have hchart : ∀ (a y : A.val.curve.N), y ∈ S.outerDomain → y ∈ (chartAt ℂ a).source →
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) (S.outerMap (Ξ y).proj) := by
    intro a y hy ha
    refine mdifferentiableAt_atlas (chart_mem_atlas ℂ a) ?_
    rw [show S.outerMap (Ξ y).proj = y from (S.outer_central y hy).2]
    exact ha
  have h1 : ∀ (a y : A.val.curve.N), y ∈ S.outerDomain → y ∈ (chartAt ℂ a).source →
      D (fun q => chartAt ℂ a (S.outerMap q)) y *
        chartFactor A.val.curve.N a (chartAt ℂ a y) = Do y := by
    intro a y hy ha
    have hq : S.outerMap (Ξ y).proj = y := (S.outer_central y hy).2
    have ha' : S.outerMap (Ξ y).proj ∈ (chartAt ℂ a).source := by rw [hq]; exact ha
    have hc := mfderiv_comp (Ξ y).proj (hchart a y hy ha) (hout y hy)
    have h := mfderiv_chart_mul a ha' (Do y)
    have hy' : chartAt ℂ a y = chartAt ℂ a (S.outerMap (Ξ y).proj) := by rw [hq]
    have hD : D (fun q => chartAt ℂ a (S.outerMap q)) y =
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ a) (S.outerMap (Ξ y).proj) (Do y)) := by
      show (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ((chartAt ℂ a) ∘ S.outerMap)
        (Ξ y).proj (Ξ y).snd) = _
      rw [hc]
      rfl
    rw [hD, hy']
    exact h
  have h2 : ∀ i y, y ∈ S.outerDomain → y ∈ S.innerDomain i →
      D (fun q => chartAt ℂ (p i) (S.outerMap q)) y =
        D (S.innerMap i) y + v i / (chartAt ℂ (p i) y - c i) := by
    intro i y hy hyi
    have ho := S.outer_central y hy
    have hi := S.inner_central i y hyi
    let q : F.T := (Ξ y).proj
    have hqo : q ∈ S.outerOpen := ho.1
    have hqi : q ∈ S.innerOpen i := hi.1
    have hb : F.F.proj q = b := ((F.geom.norm b).ν (L y)).2
    let P : F.T → ℂ := fun q' => S.parameter (F.F.proj q') i
    have heq : (fun q' => chartAt ℂ (p i) (S.outerMap q')) =ᶠ[𝓝 q]
        (fun q' => c i + (S.innerMap i q' + P q' * (S.innerMap i q')⁻¹)) := by
      filter_upwards [(S.outerOpen_open.inter (S.innerOpen_open i)).mem_nhds ⟨hqo, hqi⟩]
        with q' hq'
      have h := S.transition i q' hq'.1 hq'.2
      rw [div_eq_mul_inv] at h
      show _ = c i + (S.innerMap i q' + S.parameter (F.F.proj q') i * (S.innerMap i q')⁻¹)
      linear_combination h
    have hparam : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) S.parameter b :=
      (S.param_hol.contMDiffAt (S.param_open.mem_nhds S.param_mem)).mdifferentiableAt le_top
    have hp1 : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q) :=
      ((F.hol q).mdifferentiableAt le_top).hasMFDerivAt
    have hp2 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) S.parameter (F.F.proj q)
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      rw [hb]
      have h := hparam.hasMFDerivAt
      rwa [S.param_deriv] at h
    let pr : BaseModel g n →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hp3 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) pr (S.parameter (F.F.proj q)) pr :=
      pr.hasMFDerivAt
    have hPm := hp3.comp q (hp2.comp q hp1)
    have hPd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) P q := hPm.mdifferentiableAt
    have hPv : D P y = v i := by
      have hm : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) P q = _ := hPm.mfderiv
      show (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) P q (Ξ y).snd) = v i
      rw [hm]
      have hv : (show BaseModel g n from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj q (Ξ y).snd) = v :=
        hproj (L y)
      exact congrFun hv i
    have hI : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (S.innerMap i) q :=
      ((S.inner_hol i).contMDiffAt ((S.innerOpen_open i).mem_nhds hqi)).mdifferentiableAt le_top
    have hO : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
        (fun q' => chartAt ℂ (p i) (S.outerMap q')) q :=
      (hchart (p i) y hy (S.inner_chart_source i hyi)).comp q (hout y hy)
    have hIval : S.innerMap i q = chartAt ℂ (p i) y - c i := hi.2
    have hIne : S.innerMap i q ≠ 0 := S.overlap_nonzero i q hqo hqi
    let k : TotalModel g n → F.T := (chartAt (TotalModel g n) q).symm
    let z0 : TotalModel g n := chartAt (TotalModel g n) q q
    have hk : k z0 = q := (chartAt (TotalModel g n) q).left_inv (mem_chart_source _ q)
    have dI : DifferentiableAt ℂ (fun w => S.innerMap i (k w)) z0 := differentiableAt_comp_chart hI
    have dP : DifferentiableAt ℂ (fun w => P (k w)) z0 := differentiableAt_comp_chart hPd
    have hIne' : S.innerMap i (k z0) ≠ 0 := by rw [hk]; exact hIne
    have hinv := (hasDerivAt_inv hIne').comp_hasFDerivAt z0 dI.hasFDerivAt
    have hsum := (dI.hasFDerivAt.add (dP.hasFDerivAt.mul hinv)).const_add (c i)
    have hP0 : P (k z0) = 0 := by
      rw [hk]
      show S.parameter (F.F.proj q) i = 0
      rw [hb, S.param_zero]
      rfl
    have htend : Tendsto k (𝓝 z0) (𝓝 q) := by
      have h : ContinuousAt k z0 :=
        (chartAt (TotalModel g n) q).continuousAt_symm (mem_chart_target _ q)
      rw [ContinuousAt, hk] at h
      exact h
    have hcg : (fun w => chartAt ℂ (p i) (S.outerMap (k w))) =ᶠ[𝓝 z0]
        (fun w => c i + (S.innerMap i (k w) + P (k w) * (S.innerMap i (k w))⁻¹)) :=
      htend.eventually heq
    have hfd := hcg.fderiv_eq.trans hsum.fderiv
    have eO : D (fun q' => chartAt ℂ (p i) (S.outerMap q')) y =
        fderiv ℂ (fun w => chartAt ℂ (p i) (S.outerMap (k w))) z0 (Ξ y).snd :=
      mfderiv_eq_fderiv_chart hO _
    have eI : D (S.innerMap i) y = fderiv ℂ (fun w => S.innerMap i (k w)) z0 (Ξ y).snd :=
      mfderiv_eq_fderiv_chart hI _
    have eP : D P y = fderiv ℂ (fun w => P (k w)) z0 (Ξ y).snd :=
      mfderiv_eq_fderiv_chart hPd _
    rw [eO, eI, hfd, ← hPv, eP, ← hIval]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hP0, zero_smul,
      zero_add, smul_eq_mul, Function.comp_apply]
    rw [hk, div_eq_inv_mul]
  have hηo : ∀ y ∈ S.outerDomain, η y = Do y := fun y hy => if_pos hy
  have hηi : ∀ i y, y ∈ S.innerDomain i → η y = inn i y := by
    intro i y hyi
    by_cases hy : y ∈ S.outerDomain
    · rw [hηo y hy, ← h1 (p i) y hy (S.inner_chart_source i hyi), h2 i y hy hyi]
      exact mul_comm _ _
    · have h : ∃ i, y ∈ S.innerDomain i := ⟨i, hyi⟩
      have hi : h.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (S.inner_pairwise hne) h.choose_spec hyi
      show (if y ∈ S.outerDomain then Do y
        else if h : ∃ i, y ∈ S.innerDomain i then inn h.choose y else 0) = _
      rw [if_neg hy, dif_pos h, hi]
  refine ⟨η, ?_, ?_⟩
  · intro x hx
    by_cases hxo : x ∈ S.outerDomain
    · refine ⟨fun z => D (fun q => chartAt ℂ x (S.outerMap q)) ((chartAt ℂ x).symm z),
        ?_, ?_, ?_⟩
      · have hU : IsOpen (S.outerOpen ∩ S.outerMap ⁻¹' (chartAt ℂ x).source) :=
          S.outer_hol.continuousOn.isOpen_inter_preimage S.outerOpen_open (chartAt ℂ x).open_source
        have hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
            (fun q => chartAt ℂ x (S.outerMap q))
            (S.outerOpen ∩ S.outerMap ⁻¹' (chartAt ℂ x).source) :=
          (contMDiffOn_chart (x := x)).comp (S.outer_hol.mono inter_subset_left)
            (fun q hq => hq.2)
        have hmem : (Ξ x).proj ∈ S.outerOpen ∩ S.outerMap ⁻¹' (chartAt ℂ x).source := by
          refine ⟨(S.outer_central x hxo).1, ?_⟩
          show S.outerMap (Ξ x).proj ∈ (chartAt ℂ x).source
          rw [show S.outerMap (Ξ x).proj = x from (S.outer_central x hxo).2]
          exact mem_chart_source ℂ x
        exact analyticAt_comp_chart_symm x (mem_chart_source ℂ x)
          (contMDiffAt_mfderiv_apply hΞ hU hφ hmem)
      · filter_upwards [eventually_symm_mem x (mem_chart_source ℂ x) S.outer_open hxo]
          with z hz
        have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz.1
        have h := h1 x _ hz.2 hy
        have hne := chartFactor_ne_zero x hy
        rw [(chartAt ℂ x).right_inv hz.1] at h hne
        rw [hηo _ hz.2, ← h, mul_div_cancel_right₀ _ hne]
      · rintro ⟨j, hj⟩
        have hmk : (Ξ x).proj = F.F.mark j b := by
          have hν : (F.obj b).val.curve.ν (e.lift.symm x) = (F.obj b).val.mark j := by
            apply e.hom.injective
            rw [e.hom_ν, e.hom_mark, Diffeomorph.apply_symm_apply]
            exact hj
          show ((F.geom.norm b).ν (F.norm b (e.lift.symm x))).val = F.F.mark j b
          rw [← F.descent, hν]
          exact F.mark b j
        have hξx : (Ξ x).snd = (show TotalModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark j) b v) :=
          hmark j (L x) hmk
        have hmd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark j) b :=
          (F.sections j b).mdifferentiableAt le_top
        have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
            (fun q => chartAt ℂ x (S.outerMap q)) (F.F.mark j b) := by
          rw [← hmk]
          exact (hchart x x hxo (mem_chart_source ℂ x)).comp _ (hout x hxo)
        have hc := mfderiv_comp b hφd hmd
        have hconst : ((fun q => chartAt ℂ x (S.outerMap q)) ∘ F.F.mark j) =ᶠ[𝓝 b]
            (fun _ => chartAt ℂ x (S.outerMap (F.F.mark j b))) := by
          filter_upwards [S.marks_fixed j] with y hy
          show chartAt ℂ x (S.outerMap (F.F.mark j y)) = _
          rw [hy]
        have h0 : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
            ((fun q => chartAt ℂ x (S.outerMap q)) ∘ F.F.mark j) b = 0 := by
          rw [hconst.mfderiv_eq, mfderiv_const]
        have h := DFunLike.congr_fun (hc.symm.trans h0) v
        show D (fun q => chartAt ℂ x (S.outerMap q))
          ((chartAt ℂ x).symm (chartAt ℂ x x)) = 0
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        show (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
          (fun q => chartAt ℂ x (S.outerMap q)) (Ξ x).proj (Ξ x).snd) = 0
        rw [hξx, hmk]
        exact h
    · obtain ⟨i, hxi⟩ := (S.cover x).resolve_left hxo
      have hxs : x ∈ (chartAt ℂ (p i)).source := S.inner_chart_source i hxi
      have hne : chartAt ℂ (p i) x - c i ≠ 0 := sub_ne_zero.mpr fun h =>
        hx i ((chartAt ℂ (p i)).injOn (mem_chart_source ℂ (p i)) hxs h.symm)
      let J : ℂ → ℂ := deriv (fun w => chartAt ℂ x ((chartAt ℂ (p i)).symm w))
      let τ : ℂ → ℂ := fun z => chartAt ℂ (p i) ((chartAt ℂ x).symm z)
      refine ⟨fun z => J (τ z) *
        (D (S.innerMap i) ((chartAt ℂ x).symm z) + v i * (τ z - c i)⁻¹), ?_, ?_, ?_⟩
      · have hτ : AnalyticAt ℂ τ (chartAt ℂ x x) :=
          analyticAt_transition x (p i) (mem_chart_source ℂ x) hxs
        have hτx : τ (chartAt ℂ x x) = chartAt ℂ (p i) x := by
          show chartAt ℂ (p i) ((chartAt ℂ x).symm (chartAt ℂ x x)) = _
          rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        have hJ : AnalyticAt ℂ J (τ (chartAt ℂ x x)) := by
          rw [hτx]
          exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp
            (analyticAt_transition (p i) x hxs (mem_chart_source ℂ x)).fderiv
        have hDI : AnalyticAt ℂ (fun z => D (S.innerMap i) ((chartAt ℂ x).symm z))
            (chartAt ℂ x x) :=
          analyticAt_comp_chart_symm x (mem_chart_source ℂ x)
            (contMDiffAt_mfderiv_apply hΞ (S.innerOpen_open i) (S.inner_hol i)
              (S.inner_central i x hxi).1)
        have hinv : AnalyticAt ℂ (fun z => (τ z - c i)⁻¹) (chartAt ℂ x x) :=
          (hτ.sub analyticAt_const).inv (by
            show τ (chartAt ℂ x x) - c i ≠ 0
            rw [hτx]; exact hne)
        exact (hJ.comp hτ).mul (hDI.add (analyticAt_const.mul hinv))
      · filter_upwards [eventually_symm_mem x (mem_chart_source ℂ x) (S.inner_open i) hxi]
          with z hz
        have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz.1
        have hys : (chartAt ℂ x).symm z ∈ (chartAt ℂ (p i)).source :=
          S.inner_chart_source i hz.2
        have h := chartFactor_change (p i) x hys hy
        have hnz := chartFactor_ne_zero x hy
        rw [(chartAt ℂ x).right_inv hz.1] at h hnz
        rw [hηi i _ hz.2, div_eq_iff hnz]
        show chartFactor A.val.curve.N (p i) (chartAt ℂ (p i) ((chartAt ℂ x).symm z)) *
            (D (S.innerMap i) ((chartAt ℂ x).symm z) +
              v i / (chartAt ℂ (p i) ((chartAt ℂ x).symm z) - c i)) =
          deriv (fun w => chartAt ℂ x ((chartAt ℂ (p i)).symm w))
              (chartAt ℂ (p i) ((chartAt ℂ x).symm z)) *
            (D (S.innerMap i) ((chartAt ℂ x).symm z) +
              v i * (chartAt ℂ (p i) ((chartAt ℂ x).symm z) - c i)⁻¹) *
            chartFactor A.val.curve.N x z
        rw [h, div_eq_mul_inv]
        ring
      · rintro ⟨j, hj⟩
        exact absurd (S.marked_outer x j hj) hxo
  · intro i
    refine ⟨fun z => D (S.innerMap i) ((chartAt ℂ (p i)).symm z), ?_, ?_⟩
    · exact analyticAt_comp_chart_symm (p i) (mem_chart_source ℂ (p i))
        (contMDiffAt_mfderiv_apply hΞ (S.innerOpen_open i) (S.inner_hol i)
          (S.inner_central i (p i) (S.center_mem i)).1)
    · have hev := eventually_symm_mem (p i) (mem_chart_source ℂ (p i)) (S.inner_open i)
        (S.center_mem i)
      filter_upwards [nhdsWithin_le_nhds hev] with z hz
      have hy : (chartAt ℂ (p i)).symm z ∈ (chartAt ℂ (p i)).source :=
        (chartAt ℂ (p i)).map_target hz.1
      have hnz := chartFactor_ne_zero (p i) hy
      rw [(chartAt ℂ (p i)).right_inv hz.1] at hnz
      rw [hηi i _ hz.2, div_eq_iff hnz]
      show chartFactor A.val.curve.N (p i) (chartAt ℂ (p i) ((chartAt ℂ (p i)).symm z)) *
          (D (S.innerMap i) ((chartAt ℂ (p i)).symm z) +
            v i / (chartAt ℂ (p i) ((chartAt ℂ (p i)).symm z) - c i)) =
        (v i / (z - c i) + D (S.innerMap i) ((chartAt ℂ (p i)).symm z)) *
          chartFactor A.val.curve.N (p i) z
      rw [(chartAt ℂ (p i)).right_inv hz.1]
      ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
