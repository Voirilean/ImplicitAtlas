import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Branch

/-!
# Homogeneous solutions glue to a holomorphic lift along the nodal fibre

A solution of the homogeneous linearised Cousin problem gives the vectors `Dψ i (-w i, v)` on the
product charts.  At a node the map `(proj, X, Y)` is an immersion (the two branches are mapped to
independent directions of the two dimensional kernel of `D proj`), so the lift extends
holomorphically across the two points of the normalisation over the node with a common value.
Injectivity of the Kodaira–Spencer map then forces `v = 0`.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

namespace NodalLinear

/-- A complex derivative is also the real derivative. -/
theorem hasMFDerivAt_restrict {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {M M' : Type} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
  have h1 := h.hasMFDerivAt
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
  exact h2.restrictScalars ℝ

/-- The preferred chart has derivative the identity at its centre. -/
theorem hasMFDerivAt_chart_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) x (ContinuousLinearMap.id ℂ E) := by
  refine ⟨(chartAt E x).continuousAt (mem_chart_source _ x), ?_⟩
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, hasFDerivWithinAt_univ]
  refine (hasFDerivAt_id (𝕜 := ℂ) (chartAt E x x)).congr_of_eventuallyEq ?_
  have hm : chartAt E x x ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source _ x)
  filter_upwards [(chartAt E x).open_target.mem_nhds hm] with s hs
  exact (chartAt E x).right_inv hs

/-- The inverse of the preferred chart has derivative the identity at the centre. -/
theorem hasMFDerivAt_chart_symm_self {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm (chartAt E x x)
      (ContinuousLinearMap.id ℂ E) := by
  have hm : chartAt E x x ∈ (chartAt E x).target :=
    (chartAt E x).map_source (mem_chart_source _ x)
  have hx : (chartAt E x).symm (chartAt E x x) = x :=
    (chartAt E x).left_inv (mem_chart_source _ x)
  refine ⟨(chartAt E x).continuousAt_symm hm, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, hasFDerivWithinAt_univ, hx]
  refine (hasFDerivAt_id (𝕜 := ℂ) (chartAt E x x)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_target.mem_nhds hm] with s hs
  exact (chartAt E x).right_inv hs

/-- The normalisation of the central fibre. -/
abbrev Car {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) : Type :=
  (F.geom.norm b).surface.carrier

/-- The normalisation mapped to the total space. -/
def ν0 {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) (z : Car F b) : F.T :=
  ((F.geom.norm b).ν z).val

theorem ν0_proj {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (z : Car F b) :
    F.F.proj (ν0 F b z) = b :=
  ((F.geom.norm b).ν z).2

theorem ν0_smooth {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (ν0 F b) :=
  F.holNorm b

namespace NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : NodalCover F b)

/-! ## The base chart -/

/-- The base coordinate of the central point. -/
def s0 (_D : NodalCover F b) : BaseModel g n := chartAt (BaseModel g n) b b

/-- The product chart read in the base coordinate. -/
def Ψ (i : Fin D.m) (p : ℂ × BaseModel g n) : F.T :=
  D.ψ i p.1 ((chartAt (BaseModel g n) b).symm p.2)

/-- The domain of `Ψ`. -/
def good : Set (ℂ × BaseModel g n) :=
  Metric.ball (0 : ℂ) 1 ×ˢ
    ((chartAt (BaseModel g n) b).target ∩ (chartAt (BaseModel g n) b).symm ⁻¹' D.V)

theorem isOpen_good : IsOpen D.good :=
  Metric.isOpen_ball.prod ((chartAt (BaseModel g n) b).isOpen_inter_preimage_symm D.hV)

theorem symm_s0 : (chartAt (BaseModel g n) b).symm D.s0 = b :=
  (chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)

theorem s0_mem : D.s0 ∈ (chartAt (BaseModel g n) b).target :=
  (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)

theorem mem_good {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (z, D.s0) ∈ D.good :=
  ⟨hz, D.s0_mem, by rw [mem_preimage, D.symm_s0]; exact D.hbV⟩

theorem Ψ_s0 (i : Fin D.m) (z : ℂ) : D.Ψ i (z, D.s0) = D.ψ i z b := by
  show D.ψ i z ((chartAt (BaseModel g n) b).symm D.s0) = _
  rw [D.symm_s0]

theorem Ψ_smooth (i : Fin D.m) :
    ContMDiffOn 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (D.Ψ i) D.good := by
  have h1 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
      (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
      (fun p : ℂ × BaseModel g n => (p.1, (chartAt (BaseModel g n) b).symm p.2)) D.good :=
    contMDiffOn_fst.prod_mk
      (contMDiffOn_chart_symm.comp contMDiffOn_snd (fun p hp => hp.2.1))
  have h2 := (D.hW i).2.2.2.1.comp h1 (fun p hp => ⟨hp.1, hp.2.2⟩)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h2

theorem Ψ_mdiff (i : Fin D.m) {p : ℂ × BaseModel g n} (hp : p ∈ D.good) :
    MDifferentiableAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ i) p :=
  ((D.Ψ_smooth i).contMDiffAt (D.isOpen_good.mem_nhds hp)).mdifferentiableAt le_top

/-- A holomorphic function on an open set of the total space, read through `Ψ`, is analytic. -/
theorem analytic_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : F.T → E} {U : Set F.T} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) ω f U) (i : Fin D.m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzU : D.ψ i z b ∈ U) :
    AnalyticAt ℂ (fun p => f (D.Ψ i p)) (z, D.s0) := by
  have ho : IsOpen (D.good ∩ D.Ψ i ⁻¹' U) :=
    (D.Ψ_smooth i).continuousOn.isOpen_inter_preimage D.isOpen_good hU
  have h := hf.comp ((D.Ψ_smooth i).mono (inter_subset_left (t := D.Ψ i ⁻¹' U)))
    (fun p hp => hp.2)
  have h' : ContDiffOn ℂ ω (fun p => f (D.Ψ i p)) (D.good ∩ D.Ψ i ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.1 h
  refine (h'.contDiffAt (ho.mem_nhds ⟨D.mem_good hz, ?_⟩)).analyticAt
  rw [mem_preimage, D.Ψ_s0]
  exact hzU

/-- The derivative of `Ψ i` at a point of the central fibre. -/
def tang (i : Fin D.m) (z : ℂ) : (ℂ × BaseModel g n) →L[ℂ] TotalModel g n :=
  mfderiv 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ i) (z, D.s0)

/-- The derivative of a function on the total space along `Ψ`. -/
theorem fderiv_comp_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : F.T → E} (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (D.ψ i z b))
    (X : ℂ × BaseModel g n) :
    fderiv ℂ (fun p => f (D.Ψ i p)) (z, D.s0) X =
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (D.ψ i z b) (D.tang i z X) := by
  have hf' : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (D.Ψ i (z, D.s0)) := by
    rw [D.Ψ_s0]; exact hf
  have h := mfderiv_comp (z, D.s0) hf' (D.Ψ_mdiff i (D.mem_good hz))
  rw [mfderiv_eq_fderiv] at h
  have h' := DFunLike.congr_fun h X
  rw [D.Ψ_s0] at h'
  exact h'

/-- Derivative along the base of a function read through `Ψ`. -/
theorem mf_slice {f : ℂ × BaseModel g n → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f (z, D.s0))
    {k : F.B → ℂ} (hk : k =ᶠ[𝓝 b] fun s => f (z, chartAt (BaseModel g n) b s))
    (v : BaseModel g n) :
    (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) k b v) = fderiv ℂ f (z, D.s0) (0, v) := by
  have h1 : HasFDerivAt (fun s : BaseModel g n => ((z, s) : ℂ × BaseModel g n))
      (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) D.s0 :=
    hasFDerivAt_prod_mk_right z D.s0
  have h2 : HasFDerivAt (fun s => f (z, s))
      ((fderiv ℂ f (z, D.s0)).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) D.s0 :=
    (hf.hasFDerivAt).comp D.s0 h1
  have h3 := (h2.hasMFDerivAt).comp b (hasMFDerivAt_chart_self (E := BaseModel g n) b)
  have h4 := (h3.congr_of_eventuallyEq hk).mfderiv
  rw [h4]
  rfl

/-! ## Overlaps -/

/-- The transition function in two variables. -/
def Φ (i j : Fin D.m) (p : ℂ × BaseModel g n) : ℂ := D.φ j (D.Ψ i p)

theorem Φ_analytic {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) :
    AnalyticAt ℂ (D.Φ i j) (z, D.s0) :=
  D.analytic_comp (D.hW j).1 (D.hW j).2.2.1 i (D.ball_sub hz.1) (D.Ov_spec hz).1

theorem Φ_s0 (i j : Fin D.m) (z : ℂ) : D.Φ i j (z, D.s0) = D.G i j z := by
  show D.φ j (D.Ψ i (z, D.s0)) = _
  rw [D.Ψ_s0]
  rfl

theorem hasDerivAt_G {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) :
    HasDerivAt (D.G i j) (fderiv ℂ (D.Φ i j) (z, D.s0) (1, 0)) z := by
  have h1 : HasDerivAt (fun w : ℂ => (w, D.s0)) ((1 : ℂ), (0 : BaseModel g n)) z :=
    (hasDerivAt_id z).prod (hasDerivAt_const z D.s0)
  have h2 := ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).comp_hasDerivAt z h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (D.Φ_s0 i j w).symm)

theorem KS_eq {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) (v : BaseModel g n) :
    D.KS i j v z = fderiv ℂ (D.Φ i j) (z, D.s0) (0, v) / deriv (D.G i j) z := by
  unfold KS
  have h : (fun s => D.φ j (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => D.Φ i j (z, chartAt (BaseModel g n) b s) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.φ j (D.ψ i z s) =
      D.φ j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  rw [D.mf_slice (D.Φ_analytic hz).differentiableAt h v]

theorem Ψ_overlap {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) :
    D.Ψ i =ᶠ[𝓝 (z, D.s0)] fun p => D.Ψ j (D.Φ i j p, p.2) := by
  have hg := D.mem_good (D.ball_sub hz.1)
  have h : ∀ᶠ p in 𝓝 (z, D.s0), D.Ψ i p ∈ D.W j := by
    refine (D.Ψ_mdiff i hg).continuousAt.preimage_mem_nhds ((D.hW j).1.mem_nhds ?_)
    rw [D.Ψ_s0]; exact (D.Ov_spec hz).1
  filter_upwards [h, D.isOpen_good.mem_nhds hg] with p hp hpg
  have hproj : F.F.proj (D.Ψ i p) = (chartAt (BaseModel g n) b).symm p.2 :=
    ((D.hW i).2.2.2.2.1 p.1 hpg.1 _ hpg.2.2).2.1
  have h2 := (D.chart_mem j hp).2
  rw [hproj] at h2
  exact h2.symm

/-- The change of variables on tangent vectors over an overlap. -/
theorem tang_overlap {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) (u : ℂ) (v : BaseModel g n) :
    D.tang i z (u, v) = D.tang j (D.G i j z) (fderiv ℂ (D.Φ i j) (z, D.s0) (u, v), v) := by
  have hΦ : HasFDerivAt (fun p => (D.Φ i j p, p.2))
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).prod (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)))
      (z, D.s0) :=
    ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).prod hasFDerivAt_snd
  have hbase : (D.Φ i j (z, D.s0), D.s0) = (D.G i j z, D.s0) := by rw [D.Φ_s0]
  have hΨ : MDifferentiableAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ j)
      (D.Φ i j (z, D.s0), D.s0) := by
    rw [hbase]
    exact D.Ψ_mdiff j (D.mem_good (D.ball_sub (D.Ov_spec hz).2.1))
  have hc := hΨ.hasMFDerivAt.comp (z, D.s0) hΦ.hasMFDerivAt
  have h := (hc.congr_of_eventuallyEq (D.Ψ_overlap hz)).mfderiv
  have h' := DFunLike.congr_fun h (u, v)
  have h2 : D.tang i z (u, v) = mfderiv 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ j)
      (D.Φ i j (z, D.s0), D.s0) (fderiv ℂ (D.Φ i j) (z, D.s0) (u, v), v) := h'
  rw [h2]
  unfold tang
  rw [D.Φ_s0]
  rfl

theorem fderiv_Φ {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) (u : ℂ) (v : BaseModel g n) :
    fderiv ℂ (D.Φ i j) (z, D.s0) (u, v) = deriv (D.G i j) z * (u + D.KS i j v z) := by
  have h1 : (u, v) = u • ((1 : ℂ), (0 : BaseModel g n)) + ((0 : ℂ), v) := by
    simp
  have h2 : fderiv ℂ (D.Φ i j) (z, D.s0) (1, 0) = deriv (D.G i j) z :=
    (D.hasDerivAt_G hz).deriv.symm
  have h3 : fderiv ℂ (D.Φ i j) (z, D.s0) (0, v) = deriv (D.G i j) z * D.KS i j v z := by
    rw [D.KS_eq hz, mul_div_cancel₀ _ (D.G_deriv_ne hz)]
  rw [h1, map_add, map_smul, h2, h3, smul_eq_mul]
  ring

/-! ## The central fibre in a chart -/

theorem proj_tang (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (u : ℂ)
    (v : BaseModel g n) :
    (show BaseModel g n from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (D.ψ i z b)
        (D.tang i z (u, v))) = v := by
  have hg := D.mem_good hz
  have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
      (D.Ψ i (z, D.s0)) := (F.hol _).mdifferentiableAt le_top
  have h1 := hp.hasMFDerivAt.comp (z, D.s0) (D.Ψ_mdiff i hg).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, BaseModel g n)
      (Prod.snd : ℂ × BaseModel g n → BaseModel g n) (z, D.s0)
      (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)) :=
    hasFDerivAt_snd.hasMFDerivAt
  have h2 := (hasMFDerivAt_chart_symm_self (E := BaseModel g n) b).comp (z, D.s0) hsnd
  have he : (F.F.proj ∘ D.Ψ i) =ᶠ[𝓝 (z, D.s0)]
      ((chartAt (BaseModel g n) b).symm ∘ Prod.snd) := by
    filter_upwards [D.isOpen_good.mem_nhds hg] with p hp
    exact ((D.hW i).2.2.2.2.1 p.1 hp.1 _ hp.2.2).2.1
  have h3 := h1.mfderiv
  rw [he.mfderiv_eq, h2.mfderiv] at h3
  have h4 := DFunLike.congr_fun h3 (u, v)
  rw [D.Ψ_s0] at h4
  exact h4.symm

theorem mark_tang (i : Fin D.m) (k : Fin n) (hk : ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t)
    (v : BaseModel g n) :
    (show TotalModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark k) b v)
      = D.tang i 0 ((0 : ℂ), v) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hpair : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × BaseModel g n)
      (fun s : BaseModel g n => ((0 : ℂ), s)) D.s0
      (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) :=
    (hasFDerivAt_prod_mk_right (0 : ℂ) D.s0).hasMFDerivAt
  have hpt : chartAt (BaseModel g n) b b = D.s0 := rfl
  have hΨ : MDifferentiableAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ i)
      ((0 : ℂ), D.s0) := D.Ψ_mdiff i (D.mem_good h0)
  have h1 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
      (D.Ψ i ∘ fun s => ((0 : ℂ), s)) D.s0
      ((D.tang i 0).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) :=
    hΨ.hasMFDerivAt.comp D.s0 hpair
  rw [← hpt] at h1
  have h2 := h1.comp b (hasMFDerivAt_chart_self (E := BaseModel g n) b)
  have he : F.F.mark k =ᶠ[𝓝 b]
      ((D.Ψ i ∘ fun s => ((0 : ℂ), s)) ∘ chartAt (BaseModel g n) b) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b),
      D.hV.mem_nhds D.hbV] with t ht htV
    show F.F.mark k t =
      D.ψ i 0 ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b t))
    rw [(chartAt (BaseModel g n) b).left_inv ht]
    exact (hk t htV).symm
  have h3 := (h2.congr_of_eventuallyEq he).mfderiv
  exact DFunLike.congr_fun h3 v

/-- The `(u, 0)` and `(0, v)` parts of the derivative of the chart. -/
theorem mfderiv_split (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (u : ℂ)
    (v : BaseModel g n) (L : (ℂ × BaseModel g n) →L[ℂ] TotalModel g n)
    (hL : HasMFDerivAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
      (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z, b) L)
    (M : (ℂ × BaseModel g n) →L[ℂ] TotalModel g n)
    (hz1 : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z' => D.ψ i z' b) z
      (M.comp (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n))))
    (hv1 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (fun s => D.ψ i z s) b
      (M.comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)))) :
    L (u, v) = M (u, v) := by
  have A : L (u, 0) = M (u, 0) := by
    have hp : HasMFDerivAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
        (fun z' : ℂ => (z', b)) z (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n)) := by
      have h0 : MDifferentiableAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          (fun z' : ℂ => (z', b)) z := mdifferentiableAt_id.prod_mk mdifferentiableAt_const
      have h1 := h0.hasMFDerivAt
      rw [mfderiv_prod_left] at h1
      exact h1
    have hl : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z' => D.ψ i z' b) z
        (L.comp (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n))) :=
      hL.comp z hp
    exact DFunLike.congr_fun (hasMFDerivAt_unique hl hz1) u
  have B : L (0, v) = M (0, v) := by
    have hp : HasMFDerivAt 𝓘(ℂ, BaseModel g n) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
        (fun s : F.B => (z, s)) b (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) := by
      have h0 : MDifferentiableAt 𝓘(ℂ, BaseModel g n) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          (fun s : F.B => (z, s)) b := mdifferentiableAt_const.prod_mk mdifferentiableAt_id
      have h1 := h0.hasMFDerivAt
      rw [mfderiv_prod_right] at h1
      exact h1
    have hl : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (fun s => D.ψ i z s) b
        (L.comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) :=
      hL.comp b hp
    exact DFunLike.congr_fun (hasMFDerivAt_unique hl hv1) v
  have hsplit : ((u, v) : ℂ × BaseModel g n) = (u, 0) + (0, v) := by simp
  rw [hsplit, map_add, map_add, A, B]

theorem hasMFDerivAt_disc (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z' => D.ψ i z' b) z
      ((D.tang i z).comp (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n))) := by
  have hq : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × BaseModel g n) (fun z' : ℂ => (z', D.s0)) z
      (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n)) :=
    (hasFDerivAt_prod_mk_left z D.s0).hasMFDerivAt
  have hr : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun z' => D.Ψ i (z', D.s0)) z
      ((D.tang i z).comp (ContinuousLinearMap.inl ℂ ℂ (BaseModel g n))) :=
    (D.Ψ_mdiff i (D.mem_good hz)).hasMFDerivAt.comp z hq
  have he : (fun z' => D.ψ i z' b) = fun z' => D.Ψ i (z', D.s0) :=
    funext fun z' => (D.Ψ_s0 i z').symm
  rw [he]
  exact hr

theorem hasMFDerivAt_fibre (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (fun s => D.ψ i z s) b
      ((D.tang i z).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) := by
  have hq : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × BaseModel g n)
      (fun s : BaseModel g n => (z, s)) D.s0
      (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) :=
    (hasFDerivAt_prod_mk_right z D.s0).hasMFDerivAt
  have hr : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
      (fun s => D.Ψ i (z, s)) D.s0
      ((D.tang i z).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) :=
    (D.Ψ_mdiff i (D.mem_good hz)).hasMFDerivAt.comp D.s0 hq
  have hc : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (chartAt (BaseModel g n) b) b
      (ContinuousLinearMap.id ℂ (BaseModel g n)) := hasMFDerivAt_chart_self b
  have h := hr.comp b hc
  have he : (fun s => D.ψ i z s) =ᶠ[𝓝 b]
      ((fun s => D.Ψ i (z, s)) ∘ chartAt (BaseModel g n) b) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.ψ i z s = D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  exact h.congr_of_eventuallyEq he

theorem mdifferentiableAt_psi (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    MDifferentiableAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
      (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z, b) := by
  have h0 := (D.hW i).2.2.2.1.mdifferentiableOn le_top
  exact h0.mdifferentiableAt
    ((Metric.isOpen_ball.prod D.hV).mem_nhds (Set.mk_mem_prod hz D.hbV))

/-- Points of the central discs are smooth points. -/
theorem smooth_psi (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    D.ψ i z b ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  intro w
  have h := hasMFDerivAt_restrict ((F.hol (D.ψ i z b)).mdifferentiableAt le_top)
  rw [h.mfderiv]
  exact ⟨D.tang i z (0, w), D.proj_tang i hz 0 w⟩

/-! ## The lift on the central discs -/

/-- The lifted vector read in the chart `i`. -/
def liftAt (x : Sol D) (i : Fin D.m) (z : ℂ) : TotalModel g n := D.tang i z (-(x.w i z), x.v)

theorem liftAt_glue {x : Sol D} (hh : D.Hom x) {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j) :
    D.liftAt x i z = D.liftAt x j (D.G i j z) := by
  have h := hh.1 i j z hz
  unfold δw at h
  unfold liftAt
  rw [D.tang_overlap hz, D.fderiv_Φ hz]
  have hne := D.G_deriv_ne hz
  have h' : -(x.w i z) + D.KS i j x.v z = -(x.w j (D.G i j z) / deriv (D.G i j) z) := by
    linear_combination h
  rw [h', mul_neg, mul_div_cancel₀ _ hne]

/-- The lift at a point of the central fibre covered by a central disc. -/
def liftSm (x : Sol D) (y : F.T) : TotalModel g n :=
  open Classical in
  if h : ∃ p : Fin D.m × ℂ, p.2 ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ p.1 p.2 b = y then
    D.liftAt x h.choose.1 h.choose.2
  else 0

theorem liftSm_psi {x : Sol D} (hh : D.Hom x) (i : Fin D.m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) D.r) : D.liftSm x (D.ψ i z b) = D.liftAt x i z := by
  have h : ∃ p : Fin D.m × ℂ, p.2 ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ p.1 p.2 b = D.ψ i z b :=
    ⟨(i, z), hz, rfl⟩
  unfold liftSm
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have hO : h.choose.2 ∈ D.Ov h.choose.1 i := ⟨h1, z, hz, h2.symm⟩
  have hG : D.G h.choose.1 i h.choose.2 = z := by
    show D.φ i (D.ψ h.choose.1 h.choose.2 b) = z
    rw [h2]
    exact (D.psi_mem i (D.ball_sub hz)).2.2
  rw [D.liftAt_glue hh hO, hG]

/-! ## Derivatives of the node coordinates -/

/-- Derivative of the projection. -/
def dP (_D : NodalCover F b) (y : F.T) : TotalModel g n →L[ℂ] BaseModel g n :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y

/-- Derivative of the first node coordinate. -/
def dX (k : Fin D.δ) (y : F.T) : TotalModel g n →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X k) y

/-- Derivative of the second node coordinate. -/
def dY (k : Fin D.δ) (y : F.T) : TotalModel g n →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y k) y

/-- Derivative of the chart centred at `y0`. -/
def dC (_D : NodalCover F b) (y0 y : F.T) : TotalModel g n →L[ℂ] TotalModel g n :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (chartAt (TotalModel g n) y0) y

/-- The lift has the expected node coordinates. -/
theorem branch_tang {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) {i : Fin D.m} {k : Fin D.δ}
    {z : ℂ} (hz : z ∈ D.Dom i k) :
    D.dX k (D.ψ i z b) (D.liftAt x i z) = -(x.u k (D.X k (D.ψ i z b))) ∧
    D.dY k (D.ψ i z b) (D.liftAt x i z) = -(x.uy k (D.Y k (D.ψ i z b))) := by
  have hz1 := D.ball_sub hz.1
  set fX : ℂ × BaseModel g n → ℂ := fun p => D.X k (D.Ψ i p) with hfX
  set fY : ℂ × BaseModel g n → ℂ := fun p => D.Y k (D.Ψ i p) with hfY
  have aX : AnalyticAt ℂ fX (z, D.s0) := D.analytic_comp (D.hO k) (D.hX k) i hz1 hz.2
  have aY : AnalyticAt ℂ fY (z, D.s0) := D.analytic_comp (D.hO k) (D.hY k) i hz1 hz.2
  have mX : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X k) (D.ψ i z b) :=
    ((D.hX k).contMDiffAt ((D.hO k).mem_nhds hz.2)).mdifferentiableAt le_top
  have mY : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y k) (D.ψ i z b) :=
    ((D.hY k).contMDiffAt ((D.hO k).mem_nhds hz.2)).mdifferentiableAt le_top
  have cX : ∀ Q, D.dX k (D.ψ i z b) (D.tang i z Q) = fderiv ℂ fX (z, D.s0) Q :=
    fun Q => (D.fderiv_comp_eq i hz1 mX Q).symm
  have cY : ∀ Q, D.dY k (D.ψ i z b) (D.tang i z Q) = fderiv ℂ fY (z, D.s0) Q :=
    fun Q => (D.fderiv_comp_eq i hz1 mY Q).symm
  have hslice : HasDerivAt (fun w : ℂ => (w, D.s0)) ((1 : ℂ), (0 : BaseModel g n)) z :=
    (hasDerivAt_id z).prod (hasDerivAt_const z D.s0)
  have dXb : HasDerivAt (D.Xb i k) (fderiv ℂ fX (z, D.s0) (1, 0)) z := by
    refine (aX.differentiableAt.hasFDerivAt.comp_hasDerivAt z hslice).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    show D.X k (D.ψ i w b) = D.X k (D.Ψ i (w, D.s0))
    rw [D.Ψ_s0]
  have dYb : HasDerivAt (D.Yb i k) (fderiv ℂ fY (z, D.s0) (1, 0)) z := by
    refine (aY.differentiableAt.hasFDerivAt.comp_hasDerivAt z hslice).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    show D.Y k (D.ψ i w b) = D.Y k (D.Ψ i (w, D.s0))
    rw [D.Ψ_s0]
  have hsrc : (chartAt (BaseModel g n) b).source ∈ 𝓝 b :=
    (chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)
  have sX : (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X k (D.ψ i z s)) b x.v)
      = fderiv ℂ fX (z, D.s0) (0, x.v) := by
    refine D.mf_slice aX.differentiableAt ?_ x.v
    filter_upwards [hsrc] with s hs
    show D.X k (D.ψ i z s) =
      D.X k (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  have sY : (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y k (D.ψ i z s)) b x.v)
      = fderiv ℂ fY (z, D.s0) (0, x.v) := by
    refine D.mf_slice aY.differentiableAt ?_ x.v
    filter_upwards [hsrc] with s hs
    show D.Y k (D.ψ i z s) =
      D.Y k (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  have lin : ∀ (f : ℂ × BaseModel g n → ℂ) (a : ℂ),
      fderiv ℂ f (z, D.s0) (a, x.v) =
        a * fderiv ℂ f (z, D.s0) (1, 0) + fderiv ℂ f (z, D.s0) (0, x.v) := by
    intro f a
    have h : ((a, x.v) : ℂ × BaseModel g n) = a • ((1 : ℂ), (0 : BaseModel g n)) + (0, x.v) := by
      simp
    rw [h, map_add, map_smul, smul_eq_mul]
  have mτ : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ k) b :=
    ((D.hτ k).contMDiffAt (D.hVn.mem_nhds D.hbVn)).mdifferentiableAt le_top
  have hT : HasFDerivAt (fun s => D.τ k ((chartAt (BaseModel g n) b).symm s))
      (show BaseModel g n →L[ℂ] ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ k) b) D.s0 := by
    have h := mτ.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, hasFDerivWithinAt_univ] at h
    exact h
  have hS := hT.comp (z, D.s0) (hasFDerivAt_snd (𝕜 := ℂ) (p := (z, D.s0)))
  have hpr : (fun p => fX p * fY p) =ᶠ[𝓝 (z, D.s0)]
      ((fun s => D.τ k ((chartAt (BaseModel g n) b).symm s)) ∘ Prod.snd) := by
    have h1 : ∀ᶠ p in 𝓝 (z, D.s0), D.Ψ i p ∈ D.O k := by
      refine (D.Ψ_mdiff i (D.mem_good hz1)).continuousAt.preimage_mem_nhds
        ((D.hO k).mem_nhds ?_)
      rw [D.Ψ_s0]; exact hz.2
    filter_upwards [h1, D.isOpen_good.mem_nhds (D.mem_good hz1)] with p hp hg
    have h2 := D.hprod k _ hp
    rw [show F.F.proj (D.Ψ i p) = (chartAt (BaseModel g n) b).symm p.2 from
      ((D.hW i).2.2.2.2.1 p.1 hg.1 _ hg.2.2).2.1] at h2
    exact h2
  have key : ∀ a : ℂ, fX (z, D.s0) * fderiv ℂ fY (z, D.s0) (a, x.v)
      + fY (z, D.s0) * fderiv ℂ fX (z, D.s0) (a, x.v) = 0 := by
    intro a
    have h1 := (aX.differentiableAt.hasFDerivAt.mul aY.differentiableAt.hasFDerivAt).unique
      (hS.congr_of_eventuallyEq hpr)
    have h2 := DFunLike.congr_fun h1 (a, x.v)
    have h3 : (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ k) b x.v) = 0 := hh.2.2.2 k
    exact h2.trans h3
  have vX : fX (z, D.s0) = D.X k (D.ψ i z b) := by
    show D.X k (D.Ψ i (z, D.s0)) = _
    rw [D.Ψ_s0]
  have vY : fY (z, D.s0) = D.Y k (D.ψ i z b) := by
    show D.Y k (D.Ψ i (z, D.s0)) = _
    rw [D.Ψ_s0]
  unfold liftAt
  rw [cX, cY]
  by_cases hX0 : D.X k (D.ψ i z b) = 0
  · by_cases hY0 : D.Y k (D.ψ i z b) = 0
    · exact absurd (D.smooth_psi i hz1) ((D.hns k _ hz.2).2 ⟨hX0, hY0⟩)
    · have hA : z ∈ D.Ay i k := ⟨hz.1, hz.2, hY0⟩
      constructor
      · have h := key (-(x.w i z))
        rw [vX, vY, hX0, zero_mul, zero_add] at h
        rw [hX0, (hadm.2.1 k).2, neg_zero]
        exact (mul_eq_zero.1 h).resolve_left hY0
      · have h := hh.2.2.1 i k z hA
        unfold KSy δy at h
        rw [sY] at h
        have hne := D.Yb_deriv_ne hA
        rw [lin fY, ← dYb.deriv]
        field_simp at h
        show -(x.w i z) * deriv (D.Yb i k) z + fderiv ℂ fY (z, D.s0) (0, x.v)
          = -(x.uy k (D.Yb i k z))
        linear_combination h
  · have hA : z ∈ D.Ax i k := ⟨hz.1, hz.2, hX0⟩
    have hY0 : D.Y k (D.ψ i z b) = 0 := D.Yb_eq_zero_of_Ax hA
    constructor
    · have h := hh.2.1 i k z hA
      unfold KSx δx at h
      rw [sX] at h
      have hne := D.Xb_deriv_ne hA
      rw [lin fX, ← dXb.deriv]
      field_simp at h
      show -(x.w i z) * deriv (D.Xb i k) z + fderiv ℂ fX (z, D.s0) (0, x.v)
        = -(x.u k (D.Xb i k z))
      linear_combination h
    · have h := key (-(x.w i z))
      rw [vX, vY, hY0, zero_mul, add_zero] at h
      rw [hY0, (hadm.2.2 k).2, neg_zero]
      exact (mul_eq_zero.1 h).resolve_left hX0

/-! ## Nodes of the central fibre -/

/-- The point of the total space at the node `k`. -/
def node (k : Fin D.δ) : F.T := (F.realise b (D.q k)).val

theorem node_proj (k : Fin D.δ) : F.F.proj (D.node k) = b := (F.realise b (D.q k)).2

theorem node_mem (k : Fin D.δ) : D.node k ∈ D.O k := D.hpO k

theorem node_not_smooth (k : Fin D.δ) :
    D.node k ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
  (D.hns k _ (D.hpO k)).2 ⟨D.hX0 k, D.hY0 k⟩

theorem node_inj : Function.Injective D.node := fun _ _ h =>
  D.hq_inj ((F.realise b).injective (Subtype.ext h))

theorem exists_node {y : F.T} (hy : F.F.proj y = b)
    (hs : y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ k, y = D.node k := by
  obtain ⟨z, w, hne, hzw⟩ := (F.geom.norm b).two_lifts ⟨y, hy⟩ hs
  have hz := (hzw z).2 (Or.inl rfl)
  have hw := (hzw w).2 (Or.inr rfl)
  have ha : F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm z)) = ⟨y, hy⟩ := by
    rw [F.descent, (F.norm b).apply_symm_apply, hz]
  have hc : F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm w)) = ⟨y, hy⟩ := by
    rw [F.descent, (F.norm b).apply_symm_apply, hw]
  have hν := (F.realise b).injective (ha.trans hc.symm)
  have hac : (F.norm b).symm z ≠ (F.norm b).symm w := fun h =>
    hne ((F.norm b).symm.injective h)
  have hn : (F.obj b).val.curve.ν ((F.norm b).symm z) ∈ (F.obj b).val.curve.nodes :=
    ⟨_, _, hac, rfl, hν.symm⟩
  obtain ⟨k, hk⟩ := D.hq_all _ hn
  refine ⟨k, ?_⟩
  unfold node
  rw [hk, ha]

/-- The two points of the normalisation over a node. -/
theorem node_lifts (k : Fin D.δ) : ∃ z0 z1 : Car F b, z0 ≠ z1 ∧ ν0 F b z0 = D.node k ∧
    ν0 F b z1 = D.node k ∧ ∀ z, ν0 F b z = D.node k → z = z0 ∨ z = z1 := by
  obtain ⟨z0, z1, hne, h⟩ :=
    (F.geom.norm b).two_lifts ⟨D.node k, D.node_proj k⟩ (D.node_not_smooth k)
  exact ⟨z0, z1, hne, congrArg Subtype.val ((h z0).2 (Or.inl rfl)),
    congrArg Subtype.val ((h z1).2 (Or.inr rfl)), fun z hz => (h z).1 (Subtype.ext hz)⟩

include D in
theorem finite_bad : Set.Finite {z : Car F b |
    ν0 F b z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)} := by
  have hsub : {z : Car F b |
      ν0 F b z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)} ⊆
      ⋃ k, {z | ν0 F b z = D.node k} := by
    intro z hz
    obtain ⟨k, hk⟩ := D.exists_node (ν0_proj z) hz
    exact mem_iUnion.2 ⟨k, hk⟩
  refine (Set.finite_iUnion fun k => ?_).subset hsub
  obtain ⟨z0, z1, -, -, -, h⟩ := D.node_lifts k
  refine (Set.toFinite {z0, z1}).subset fun z hz => ?_
  simpa using h z hz

include D in
/-- Near any point of the normalisation the other points lie over smooth points. -/
theorem good_nhds (z0 : Car F b) : ∀ᶠ z in 𝓝 z0, z ≠ z0 →
    ν0 F b z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  have hc := ((D.finite_bad).diff (t := {z0})).isClosed
  have h0 : z0 ∈ ({z : Car F b |
      ν0 F b z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)} \ {z0})ᶜ :=
    fun h => h.2 rfl
  filter_upwards [hc.isOpen_compl.mem_nhds h0] with z hz hne
  by_contra h
  exact hz ⟨h, hne⟩

/-- At the point `z0` the function `P` is a coordinate of the normalisation and `Q` vanishes. -/
def IsBranch (_D : NodalCover F b) (P Q : F.T → ℂ) (z0 : Car F b) : Prop :=
  (∃ α : ℂ, α ≠ 0 ∧ HasStrictDerivAt (fun w => P (ν0 F b ((chartAt ℂ z0).symm w))) α
    (chartAt ℂ z0 z0)) ∧
  ∀ᶠ w in 𝓝 (chartAt ℂ z0 z0), Q (ν0 F b ((chartAt ℂ z0).symm w)) = 0

theorem branch_or (k : Fin D.δ) (z0 : Car F b) (hz0 : ν0 F b z0 = D.node k) :
    D.IsBranch (D.X k) (D.Y k) z0 ∨ D.IsBranch (D.Y k) (D.X k) z0 := by
  set e := chartAt ℂ z0 with he
  set w0 := e z0 with hw0d
  set h : ℂ → F.T := fun w => ν0 F b (e.symm w) with hhd
  have hez : e.symm w0 = z0 := e.left_inv (mem_chart_source _ z0)
  have hh0 : h w0 = D.node k := by simp only [h, hez, hz0]
  have hsm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω h e.target :=
    (ν0_smooth F b).comp_contMDiffOn contMDiffOn_chart_symm
  have hwt : w0 ∈ e.target := e.map_source (mem_chart_source _ z0)
  have hes : ContinuousAt e.symm w0 := e.continuousAt_symm hwt
  have hhc : ContinuousAt h w0 :=
    (hsm.contMDiffAt (e.open_target.mem_nhds hwt)).continuousAt
  have hev : ∀ᶠ w in 𝓝 w0, w ∈ e.target ∧ h w ∈ D.O k ∧
      (e.symm w ≠ z0 → h w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) := by
    have h1 : ∀ᶠ w in 𝓝 w0, w ∈ e.target := e.open_target.mem_nhds hwt
    have h2 : ∀ᶠ w in 𝓝 w0, h w ∈ D.O k :=
      hhc.preimage_mem_nhds ((D.hO k).mem_nhds (by rw [hh0]; exact D.node_mem k))
    have h3 := D.good_nhds z0
    rw [← hez] at h3
    have h4 := hes.eventually h3
    rw [hez] at h4
    filter_upwards [h1, h2, h4] with w a c d
    exact ⟨a, c, d⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have diff : ∀ P : F.T → ℂ, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω P (D.O k) →
      DifferentiableOn ℂ (fun w => P (h w)) (Metric.ball w0 ρ) := by
    intro P hP
    have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => P (h w)) (Metric.ball w0 ρ) :=
      hP.comp (hsm.mono fun w hw => (hball w hw).1) (fun w hw => (hball w hw).2.1)
    exact (contMDiffOn_iff_contDiffOn.1 hc).differentiableOn le_top
  have hpr : ∀ w, F.F.proj (h w) = b := fun w => ν0_proj _
  have prod0 : ∀ w ∈ Metric.ball w0 ρ, D.X k (h w) * D.Y k (h w) = 0 := by
    intro w hw
    rw [D.hprod k _ (hball w hw).2.1, hpr, D.hτb]
  have one_zero : (∀ w ∈ Metric.ball w0 ρ, D.X k (h w) = 0) ∨
      (∀ w ∈ Metric.ball w0 ρ, D.Y k (h w) = 0) := by
    by_cases hX : ∀ w ∈ Metric.ball w0 ρ, D.X k (h w) = 0
    · exact Or.inl hX
    · right
      push_neg at hX
      obtain ⟨w1, hw1, hne⟩ := hX
      have hfa := (diff _ (D.hX k)).analyticOnNhd Metric.isOpen_ball
      have hga := (diff _ (D.hY k)).analyticOnNhd Metric.isOpen_ball
      have hz : (fun w => D.Y k (h w)) =ᶠ[𝓝 w1] 0 := by
        have hc : ContinuousAt (fun w => D.X k (h w)) w1 := (hfa w1 hw1).continuousAt
        filter_upwards [hc.eventually_ne hne, Metric.isOpen_ball.mem_nhds hw1] with w h1 h2
        exact (mul_eq_zero.1 (prod0 w h2)).resolve_left h1
      exact fun w hw => hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 hz hw
  have key : ∀ P Q : F.T → ℂ, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω P (D.O k) →
      (∀ y ∈ D.O k, ∀ y' ∈ D.O k, F.F.proj y = F.F.proj y' → P y = P y' → Q y = Q y' → y = y') →
      (∀ w ∈ Metric.ball w0 ρ, Q (h w) = 0) → D.IsBranch P Q z0 := by
    intro P Q hP hPQ hQ
    have inj : InjOn (fun w => P (h w)) (Metric.ball w0 ρ) := by
      intro w hw w' hw' heq
      have hyy : h w = h w' := hPQ _ (hball w hw).2.1 _ (hball w' hw').2.1
        (by rw [hpr, hpr]) heq (by rw [hQ w hw, hQ w' hw'])
      have hν : (F.geom.norm b).ν (e.symm w) = (F.geom.norm b).ν (e.symm w') := Subtype.ext hyy
      have hee : e.symm w = e.symm w' := by
        by_cases hs : h w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
        · exact (F.geom.norm b).unique_lift _ _ hs hν
        · have h1 : e.symm w = z0 := by_contra fun hc => hs ((hball w hw).2.2 hc)
          have h2 : e.symm w' = z0 := by_contra fun hc => hs (hyy ▸ (hball w' hw').2.2 hc)
          rw [h1, h2]
      have h3 := congrArg e hee
      rwa [e.right_inv (hball w hw).1, e.right_inv (hball w' hw').1] at h3
    have hw0 : w0 ∈ Metric.ball w0 ρ := Metric.mem_ball_self hρ
    have hne := deriv_ne_zero_of_injOn Metric.isOpen_ball (diff P hP) inj hw0
    exact ⟨⟨_, hne, ((diff P hP).analyticOnNhd Metric.isOpen_ball w0
      hw0).hasStrictFDerivAt.hasStrictDerivAt⟩,
      Filter.eventually_of_mem (Metric.ball_mem_nhds _ hρ) hQ⟩
  rcases one_zero with hX | hY
  · exact Or.inr (key (D.Y k) (D.X k) (D.hY k)
      (fun y hy y' hy' hp h1 h2 => D.hinj k y hy y' hy' hp h2 h1) hX)
  · exact Or.inl (key (D.X k) (D.Y k) (D.hX k) (D.hinj k) hY)

/-- The two points over a node lie on different branches. -/
theorem not_same_branch (k : Fin D.δ) {P Q : F.T → ℂ} (hP0 : P (D.node k) = 0)
    (hPQ : ∀ y ∈ D.O k, ∀ y' ∈ D.O k, F.F.proj y = F.F.proj y' → P y = P y' → Q y = Q y' → y = y')
    (hns : ∀ y ∈ D.O k,
      y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → P y = 0)
    {z0 z1 : Car F b} (hne : z0 ≠ z1) (h0 : ν0 F b z0 = D.node k) (h1 : ν0 F b z1 = D.node k)
    (b0 : D.IsBranch P Q z0) (b1 : D.IsBranch P Q z1) : False := by
  obtain ⟨U0, U1, hU0, hU1, hz0U, hz1U, hd⟩ := t2_separation hne
  have img : ∀ (z : Car F b) (U : Set (Car F b)), IsOpen U → z ∈ U → ν0 F b z = D.node k →
      D.IsBranch P Q z → ∀ᶠ t in 𝓝 (0 : ℂ), ∃ z' ∈ U,
        ν0 F b z' ∈ D.O k ∧ Q (ν0 F b z') = 0 ∧ P (ν0 F b z') = t := by
    rintro z U hU hzU hz ⟨⟨α, hα, hder⟩, hQ⟩
    set e := chartAt ℂ z with he
    have hez : e.symm (e z) = z := e.left_inv (mem_chart_source _ z)
    have hes : ContinuousAt e.symm (e z) :=
      e.continuousAt_symm (e.map_source (mem_chart_source _ z))
    have a1 : ∀ᶠ w in 𝓝 (e z), e.symm w ∈ U :=
      hes.preimage_mem_nhds (hU.mem_nhds (by rwa [hez]))
    have a2 : ∀ᶠ w in 𝓝 (e z), ν0 F b (e.symm w) ∈ D.O k := by
      have hc : ContinuousAt (fun w => ν0 F b (e.symm w)) (e z) :=
        (ν0_smooth F b).continuous.continuousAt.comp hes
      refine hc.preimage_mem_nhds ((D.hO k).mem_nhds ?_)
      show ν0 F b (e.symm (e z)) ∈ D.O k
      rw [hez, hz]; exact D.node_mem k
    have hmap := hder.map_nhds_eq hα
    rw [show P (ν0 F b (e.symm (e z))) = 0 by rw [hez, hz, hP0]] at hmap
    rw [← hmap, Filter.eventually_map]
    filter_upwards [a1, a2, hQ] with w c1 c2 c3
    exact ⟨e.symm w, c1, c2, c3, rfl⟩
  have h := (img z0 U0 hU0 hz0U h0 b0).and (img z1 U1 hU1 hz1U h1 b1)
  have h' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h => h
  obtain ⟨t, ⟨⟨a, ha, haO, haQ, haP⟩, ⟨c, hc, hcO, hcQ, hcP⟩⟩, ht⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and h').exists
  have heq : ν0 F b a = ν0 F b c := hPQ _ haO _ hcO (by rw [ν0_proj, ν0_proj])
    (haP.trans hcP.symm) (haQ.trans hcQ.symm)
  have hs : ν0 F b a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    by_contra hn
    exact ht (haP.symm.trans (hns _ haO hn))
  have hac : a = c := (F.geom.norm b).unique_lift a c hs (Subtype.ext heq)
  exact Set.disjoint_left.1 hd ha (hac ▸ hc)

/-- The tangent vector of a branch at a node. -/
theorem branch_tangent (k : Fin D.δ) {P Q : F.T → ℂ}
    (hP : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω P (D.O k))
    (hQ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Q (D.O k))
    (z : Car F b) (hz : ν0 F b z = D.node k) (hb : D.IsBranch P Q z) :
    ∃ t : TotalModel g n, D.dP (D.node k) t = 0 ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) P (D.node k) t) ≠ 0 ∧
      (show ℂ from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) Q (D.node k) t) = 0 := by
  obtain ⟨⟨α, hα, hder⟩, hQ0⟩ := hb
  set e := chartAt ℂ z with he
  set h : ℂ → F.T := fun w => ν0 F b (e.symm w) with hhd
  have hez : e.symm (e z) = z := e.left_inv (mem_chart_source _ z)
  have hh0 : h (e z) = D.node k := by simp only [h, hez, hz]
  have mh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) h (e z) := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm (e z) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ z)
        (e.map_source (mem_chart_source _ z))
    exact ((ν0_smooth F b _).mdifferentiableAt le_top).comp (e z) h1
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : F.T → E),
      MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (D.node k) →
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (D.node k)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) h (e z) (1 : ℂ))
        = fderiv ℂ (f ∘ h) (e z) (1 : ℂ) := by
    intro E _ _ f hf
    rw [← hh0] at hf ⊢
    have h1 := mfderiv_comp (e z) hf mh
    rw [mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 (1 : ℂ)).symm
  have hO : D.O k ∈ 𝓝 (D.node k) := (D.hO k).mem_nhds (D.node_mem k)
  refine ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) h (e z) (1 : ℂ), ?_, ?_, ?_⟩
  · have hp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (h (e z)) :=
      (F.hol _).mdifferentiableAt le_top
    have h1 := mfderiv_comp (e z) hp mh
    have hc : F.F.proj ∘ h = fun _ => b := funext fun w => ν0_proj _
    rw [hc, mfderiv_const] at h1
    have h2 := DFunLike.congr_fun h1 (1 : ℂ)
    unfold dP
    rw [← hh0]
    exact h2.symm
  · have h1 := key P ((hP.contMDiffAt hO).mdifferentiableAt le_top)
    have h2 : fderiv ℂ (P ∘ h) (e z) (1 : ℂ) = α := hder.hasDerivAt.deriv
    intro h0
    exact hα (h2.symm.trans (h1.symm.trans h0))
  · have h1 := key Q ((hQ.contMDiffAt hO).mdifferentiableAt le_top)
    have h2 : (Q ∘ h) =ᶠ[𝓝 (e z)] fun _ => (0 : ℂ) := hQ0
    refine h1.trans ?_
    rw [h2.fderiv_eq]
    simp

theorem finrank_ker_dP (k : Fin D.δ) :
    Module.finrank ℂ (LinearMap.ker (D.dP (D.node k)).toLinearMap) ≤ 2 := by
  obtain ⟨m, a, bb, hy, -, hmaps, ha, hasymm, hbb, -, heq⟩ :=
    F.geom.nodes _ (D.node_not_smooth k)
  set y := D.node k with hyd
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have ma : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) a y :=
    (ha.contMDiffAt (a.open_source.mem_nhds hy)).mdifferentiableAt h1le
  have mas : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) a.symm (a y) :=
    (hasymm.contMDiffAt (a.open_target.mem_nhds (a.map_source hy))).mdifferentiableAt h1le
  set Da : TotalModel g n →L[ℝ] ℂ × ℂ × (Fin m → ℂ) :=
    mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) a y with hDa
  have Dainj : ∀ h, Da h = 0 → h = 0 := by
    intro h h0
    have hid : (a.symm ∘ a) =ᶠ[𝓝 y] id := by
      filter_upwards [a.open_source.mem_nhds hy] with w hw
      exact a.left_inv hw
    have h2 := mfderiv_comp y mas ma
    rw [hid.mfderiv_eq, mfderiv_id] at h2
    have h3 := DFunLike.congr_fun h2 h
    have h4 : h = mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) a.symm (a y)
        (Da h) := h3
    rw [h4, h0]
    exact map_zero _
  have third : ∀ h : TotalModel g n, D.dP y h = 0 → (Da h).2.2 = 0 := by
    intro h h0
    have mbb : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) bb (F.F.proj y) :=
      (hbb.contMDiffAt (bb.open_source.mem_nhds (hmaps hy))).mdifferentiableAt h1le
    have mp := hasMFDerivAt_restrict ((F.hol y).mdifferentiableAt le_top)
    have L := ((ContinuousLinearMap.snd ℝ ℂ (Fin m → ℂ)).hasMFDerivAt).comp y
      (mbb.hasMFDerivAt.comp y mp)
    have R := (((ContinuousLinearMap.snd ℝ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ)))).hasMFDerivAt).comp y ma.hasMFDerivAt
    have eqf : (fun y' => (bb (F.F.proj y')).2) =ᶠ[𝓝 y] fun y' => (a y').2.2 := by
      filter_upwards [a.open_source.mem_nhds hy] with y' hy'
      rw [heq y' hy']
    have h1 := hasMFDerivAt_unique L (R.congr_of_eventuallyEq eqf)
    have h2 := DFunLike.congr_fun h1 h
    refine h2.symm.trans ?_
    show (mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) bb (F.F.proj y) (D.dP y h)).2 = 0
    rw [h0]
    exact congrArg Prod.snd (map_zero (mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, ℂ × (Fin m → ℂ)) bb
      (F.F.proj y)))
  set K := LinearMap.ker (D.dP y).toLinearMap with hK
  let T : K →ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun h => ((Da h.1).1, (Da h.1).2.1)
      map_add' := fun h h' => by
        show ((Da (h.1 + h'.1)).1, (Da (h.1 + h'.1)).2.1) = _
        rw [map_add]
        rfl
      map_smul' := fun c h => by
        show ((Da (c • h.1)).1, (Da (c • h.1)).2.1) = c • ((Da h.1).1, (Da h.1).2.1)
        rw [map_smul]
        rfl }
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro h h0
    have h1 : (Da h.1).1 = 0 := congrArg Prod.fst h0
    have h2 : (Da h.1).2.1 = 0 := congrArg Prod.snd h0
    have h3 : (Da h.1).2.2 = 0 := third h.1 h.2
    have h4 : Da h.1 = 0 := Prod.ext h1 (Prod.ext h2 h3)
    exact Subtype.ext (Dainj _ h4)
  have h5 := LinearMap.finrank_le_finrank_of_injective hT
  have h6 : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have h7 := finrank_real_of_complex K
  omega

/-- `(proj, X, Y)` is an immersion at a node. -/
theorem node_immersion (k : Fin D.δ) (h : TotalModel g n) (hP : D.dP (D.node k) h = 0)
    (hX : D.dX k (D.node k) h = 0) (hY : D.dY k (D.node k) h = 0) : h = 0 := by
  have tail : ∀ t0 t1 : TotalModel g n, D.dP (D.node k) t0 = 0 → D.dP (D.node k) t1 = 0 →
      D.dX k (D.node k) t0 ≠ 0 → D.dY k (D.node k) t0 = 0 →
      D.dY k (D.node k) t1 ≠ 0 → D.dX k (D.node k) t1 = 0 → h = 0 := by
    intro t0 t1 p0 p1 x0 y0 y1 x1
    set K := LinearMap.ker (D.dP (D.node k)).toLinearMap with hK
    let R : K →ₗ[ℂ] ℂ × ℂ :=
      ((D.dX k (D.node k)).toLinearMap.prod (D.dY k (D.node k)).toLinearMap).comp K.subtype
    have hR : ∀ t : K, R t = (D.dX k (D.node k) t.1, D.dY k (D.node k) t.1) := fun _ => rfl
    have surj : Function.Surjective R := by
      rintro ⟨a, c⟩
      refine ⟨(a / D.dX k (D.node k) t0) • ⟨t0, p0⟩ + (c / D.dY k (D.node k) t1) • ⟨t1, p1⟩, ?_⟩
      rw [map_add, map_smul, map_smul, hR, hR]
      simp only [y0, x1, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero,
        zero_add]
      rw [div_mul_cancel₀ _ x0, div_mul_cancel₀ _ y1]
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    rw [LinearMap.range_eq_top.2 surj, finrank_top, Module.finrank_prod,
      Module.finrank_self] at h1
    have h2 : Module.finrank ℂ K ≤ 2 := D.finrank_ker_dP k
    have h3 : LinearMap.ker R = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      omega
    have h4 : (⟨h, hP⟩ : K) ∈ LinearMap.ker R := by
      rw [LinearMap.mem_ker, hR, hX, hY]
      rfl
    rw [h3, Submodule.mem_bot] at h4
    exact congrArg Subtype.val h4
  obtain ⟨z0, z1, hne, e0, e1, -⟩ := D.node_lifts k
  have nsX : ∀ y ∈ D.O k, y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      D.X k y = 0 := fun y hy hn => ((D.hns k y hy).1 hn).1
  have nsY : ∀ y ∈ D.O k, y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      D.Y k y = 0 := fun y hy hn => ((D.hns k y hy).1 hn).2
  have inj' : ∀ y ∈ D.O k, ∀ y' ∈ D.O k, F.F.proj y = F.F.proj y' → D.Y k y = D.Y k y' →
      D.X k y = D.X k y' → y = y' :=
    fun y hy y' hy' hp h1 h2 => D.hinj k y hy y' hy' hp h2 h1
  rcases D.branch_or k z0 e0 with b0 | b0 <;> rcases D.branch_or k z1 e1 with b1 | b1
  · exact (D.not_same_branch k (D.hX0 k) (D.hinj k) nsX hne e0 e1 b0 b1).elim
  · obtain ⟨t0, p0, x0, y0⟩ := D.branch_tangent k (D.hX k) (D.hY k) z0 e0 b0
    obtain ⟨t1, p1, y1, x1⟩ := D.branch_tangent k (D.hY k) (D.hX k) z1 e1 b1
    exact tail t0 t1 p0 p1 x0 y0 y1 x1
  · obtain ⟨t0, p0, x0, y0⟩ := D.branch_tangent k (D.hX k) (D.hY k) z1 e1 b1
    obtain ⟨t1, p1, y1, x1⟩ := D.branch_tangent k (D.hY k) (D.hX k) z0 e0 b0
    exact tail t0 t1 p0 p1 x0 y0 y1 x1
  · exact (D.not_same_branch k (D.hY0 k) inj' nsY hne e0 e1 b0 b1).elim

/-! ## Holomorphic extension across a node -/

theorem fderiv_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : F.T → E}
    (y0 : F.T) {y : F.T} (hy : y ∈ (chartAt (TotalModel g n) y0).source)
    (hf : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f y) (h : TotalModel g n) :
    fderiv ℂ (fun w => f ((chartAt (TotalModel g n) y0).symm w))
      (chartAt (TotalModel g n) y0 y) (D.dC y0 y h)
      = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f y h := by
  unfold dC
  set C := chartAt (TotalModel g n) y0 with hC
  have mC : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) C y :=
    mdifferentiableAt_atlas (chart_mem_atlas _ y0) hy
  have mCs : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) C.symm (C y) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ y0) (C.map_source hy)
  have hf' : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) f (C.symm (C y)) := by
    rw [C.left_inv hy]; exact hf
  have mfC : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, E) (f ∘ C.symm) (C y) :=
    hf'.comp (C y) mCs
  have heq : f =ᶠ[𝓝 y] (f ∘ C.symm) ∘ C := by
    filter_upwards [C.open_source.mem_nhds hy] with y' hy'
    simp only [Function.comp_apply, C.left_inv hy']
  rw [heq.mfderiv_eq, mfderiv_comp y mfC mC, mfderiv_eq_fderiv]
  rfl

/-- Near a node the lift is the restriction of a holomorphic vector field. -/
theorem node_extension {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) (k : Fin D.δ) :
    ∃ (val : TotalModel g n) (ξt : TotalModel g n → TotalModel g n),
      ContDiffAt ℂ ω ξt (chartAt (TotalModel g n) (D.node k) (D.node k)) ∧
      ξt (chartAt (TotalModel g n) (D.node k) (D.node k)) = val ∧
      D.dP (D.node k) val = x.v ∧
      ∀ᶠ y in 𝓝 (D.node k), F.F.proj y = b →
        y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        D.dC (D.node k) y (D.liftSm x y) = ξt (chartAt (TotalModel g n) (D.node k) y) := by
  set y0 := D.node k with hy0d
  set C := chartAt (TotalModel g n) y0 with hC
  set cB := chartAt (BaseModel g n) b with hcB
  set w0 := C y0 with hw0d
  have hy0C : y0 ∈ C.source := mem_chart_source _ y0
  have hy0O : y0 ∈ D.O k := D.node_mem k
  set U : Set (TotalModel g n) := C.target ∩ C.symm ⁻¹' (D.O k ∩ F.F.proj ⁻¹' cB.source)
    with hU
  have hUo : IsOpen U := C.isOpen_inter_preimage_symm
    ((D.hO k).inter (cB.open_source.preimage F.F.proj_continuous))
  have hw0 : w0 ∈ U := by
    refine ⟨C.map_source hy0C, ?_⟩
    rw [mem_preimage, C.left_inv hy0C]
    refine ⟨hy0O, ?_⟩
    rw [mem_preimage, D.node_proj]
    exact mem_chart_source _ b
  have hCs : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω C.symm U :=
    contMDiffOn_chart_symm.mono inter_subset_left
  have a1 : ContDiffOn ℂ ω (fun w => cB (F.F.proj (C.symm w))) U :=
    contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_chart.comp (F.hol.comp_contMDiffOn hCs) (fun w hw => hw.2.2))
  have a2 : ContDiffOn ℂ ω (fun w => D.X k (C.symm w)) U :=
    contMDiffOn_iff_contDiffOn.1 ((D.hX k).comp hCs fun w hw => hw.2.1)
  have a3 : ContDiffOn ℂ ω (fun w => D.Y k (C.symm w)) U :=
    contMDiffOn_iff_contDiffOn.1 ((D.hY k).comp hCs fun w hw => hw.2.1)
  set Φt : TotalModel g n → BaseModel g n × ℂ × ℂ :=
    fun w => (cB (F.F.proj (C.symm w)), D.X k (C.symm w), D.Y k (C.symm w)) with hΦt
  have aΦ : ContDiffOn ℂ ω Φt U := a1.prod (a2.prod a3)
  have dΦ : ∀ y ∈ C.source, C y ∈ U → F.F.proj y = b → ∀ h,
      fderiv ℂ Φt (C y) (D.dC y0 y h) = (D.dP y h, D.dX k y h, D.dY k y h) := by
    intro y hy hyU hyb h
    have hCsy : C.symm (C y) = y := C.left_inv hy
    have hyO : y ∈ D.O k := hCsy ▸ hyU.2.1
    have mB : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cB (F.F.proj y)
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      rw [hyb]; exact hasMFDerivAt_chart_self b
    have mcp := mB.comp y ((F.hol y).mdifferentiableAt le_top).hasMFDerivAt
    have mp : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
        (fun y' => cB (F.F.proj y')) y := mcp.mdifferentiableAt
    have mX : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X k) y :=
      ((D.hX k).contMDiffAt ((D.hO k).mem_nhds hyO)).mdifferentiableAt le_top
    have mY : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y k) y :=
      ((D.hY k).contMDiffAt ((D.hO k).mem_nhds hyO)).mdifferentiableAt le_top
    have e1 := D.fderiv_chart y0 hy mp h
    have e2 := D.fderiv_chart y0 hy mX h
    have e3 := D.fderiv_chart y0 hy mY h
    have d1 := ((a1.contDiffAt (hUo.mem_nhds hyU)).differentiableAt le_top).hasFDerivAt
    have d2 := ((a2.contDiffAt (hUo.mem_nhds hyU)).differentiableAt le_top).hasFDerivAt
    have d3 := ((a3.contDiffAt (hUo.mem_nhds hyU)).differentiableAt le_top).hasFDerivAt
    have d := (d1.prod (d2.prod d3)).fderiv
    refine (DFunLike.congr_fun d (D.dC y0 y h)).trans ?_
    refine Prod.ext ?_ (Prod.ext e2 e3)
    refine e1.trans ?_
    exact DFunLike.congr_fun mcp.mfderiv h
  have hdC0 : ∀ h, D.dC y0 y0 h = h := fun h =>
    DFunLike.congr_fun (hasMFDerivAt_chart_self (E := TotalModel g n) y0).mfderiv h
  have dΦ0 : ∀ h, fderiv ℂ Φt w0 h = (D.dP y0 h, D.dX k y0 h, D.dY k y0 h) := by
    intro h
    have h1 := dΦ y0 hy0C hw0 (D.node_proj k) h
    rwa [hdC0] at h1
  have hinj : LinearMap.ker (fderiv ℂ Φt w0).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro h h0
    have h1 := (dΦ0 h).symm.trans h0
    exact D.node_immersion k h (congrArg Prod.fst h1) (congrArg (fun p => p.2.1) h1)
      (congrArg (fun p => p.2.2) h1)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  set Lc : (BaseModel g n × ℂ × ℂ) →L[ℂ] TotalModel g n := LinearMap.toContinuousLinearMap L
    with hLc
  set M : TotalModel g n → (TotalModel g n →L[ℂ] TotalModel g n) :=
    fun w => Lc.comp (fderiv ℂ Φt w) with hM
  have hM0 : M w0 = 1 := by
    refine ContinuousLinearMap.ext fun h => ?_
    exact LinearMap.congr_fun hL h
  have aΦ' : ContDiffOn ℂ ω (fderiv ℂ Φt) U := aΦ.fderiv_of_isOpen hUo le_top
  have hMc : ContDiffOn ℂ ω M U := contDiffOn_const.clm_comp aΦ'
  have hMinv : ∀ᶠ w in 𝓝 w0, IsUnit (M w) := by
    refine (hMc.continuousOn.continuousAt (hUo.mem_nhds hw0)).preimage_mem_nhds
      (Units.isOpen.mem_nhds ?_)
    rw [hM0]; exact isUnit_one
  set η : TotalModel g n → BaseModel g n × ℂ × ℂ :=
    fun w => (x.v, -(x.u k (D.X k (C.symm w))), -(x.uy k (D.Y k (C.symm w)))) with hη
  set ξt : TotalModel g n → TotalModel g n := fun w => Ring.inverse (M w) (Lc (η w)) with hξt
  have hX00 : D.X k (C.symm w0) = 0 := by
    rw [hw0d, C.left_inv hy0C]; exact D.hX0 k
  have hY00 : D.Y k (C.symm w0) = 0 := by
    rw [hw0d, C.left_inv hy0C]; exact D.hY0 k
  have h0δ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.δr := Metric.mem_ball_self D.hδr
  have hηc : ContDiffAt ℂ ω η w0 := by
    have hu : ContDiffAt ℂ ω (x.u k) (D.X k (C.symm w0)) := by
      rw [hX00]
      exact (((hadm.2.1 k).1.analyticOnNhd Metric.isOpen_ball) 0 h0δ).contDiffAt
    have huy : ContDiffAt ℂ ω (x.uy k) (D.Y k (C.symm w0)) := by
      rw [hY00]
      exact (((hadm.2.2 k).1.analyticOnNhd Metric.isOpen_ball) 0 h0δ).contDiffAt
    exact contDiffAt_const.prod
      ((hu.comp w0 (a2.contDiffAt (hUo.mem_nhds hw0))).neg.prod
        (huy.comp w0 (a3.contDiffAt (hUo.mem_nhds hw0))).neg)
  have hξc : ContDiffAt ℂ ω ξt w0 := by
    have hr : ContDiffAt ℂ ω Ring.inverse (M w0) := by
      rw [hM0]
      exact contDiffAt_ring_inverse ℂ (1 : (TotalModel g n →L[ℂ] TotalModel g n)ˣ)
    have hinv : ContDiffAt ℂ ω (fun w => Ring.inverse (M w)) w0 :=
      hr.comp w0 (hMc.contDiffAt (hUo.mem_nhds hw0))
    exact hinv.clm_apply (Lc.contDiff.contDiffAt.comp w0 hηc)
  have sol : ∀ y ∈ C.source, C y ∈ U → IsUnit (M (C y)) → F.F.proj y = b →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      fderiv ℂ Φt (C y) (D.dC y0 y (D.liftSm x y)) = η (C y) ∧
        D.dC y0 y (D.liftSm x y) = ξt (C y) := by
    intro y hy hyU hu hyb hs
    have hCsy : C.symm (C y) = y := C.left_inv hy
    have hyO : y ∈ D.O k := hCsy ▸ hyU.2.1
    obtain ⟨i, z, hz, hψ⟩ := D.exists_disc hyb hs
    have hl : D.liftSm x y = D.liftAt x i z := by rw [← hψ]; exact D.liftSm_psi hh i hz
    have hzD : z ∈ D.Dom i k := ⟨hz, by rw [hψ]; exact hyO⟩
    have br := D.branch_tang hadm hh hzD
    rw [hψ, ← hl] at br
    have hp : D.dP y (D.liftSm x y) = x.v := by
      rw [hl, ← hψ]; exact D.proj_tang i (D.ball_sub hz) _ _
    have h1 : fderiv ℂ Φt (C y) (D.dC y0 y (D.liftSm x y)) = η (C y) := by
      rw [dΦ y hy hyU hyb, hp, br.1, br.2]
      simp only [η, hCsy]
    refine ⟨h1, ?_⟩
    have h2 : M (C y) (D.dC y0 y (D.liftSm x y)) = Lc (η (C y)) := congrArg Lc h1
    show _ = Ring.inverse (M (C y)) (Lc (η (C y)))
    rw [← h2]
    have h3 := Ring.inverse_mul_cancel _ hu
    exact (DFunLike.congr_fun h3 _).symm
  have hev : ∀ᶠ y in 𝓝 y0, y ∈ C.source ∧ C y ∈ U ∧ IsUnit (M (C y)) := by
    have hc := C.continuousAt hy0C
    have h1 : ∀ᶠ y in 𝓝 y0, y ∈ C.source := C.open_source.mem_nhds hy0C
    have h2 : ∀ᶠ y in 𝓝 y0, C y ∈ U := hc.preimage_mem_nhds (hUo.mem_nhds hw0)
    have h3 : ∀ᶠ y in 𝓝 y0, IsUnit (M (C y)) := hc.eventually hMinv
    filter_upwards [h1, h2, h3] with y c1 c2 c3
    exact ⟨c1, c2, c3⟩
  refine ⟨ξt w0, ξt, hξc, rfl, ?_, ?_⟩
  · obtain ⟨z0, -, -, e0, -, -⟩ := D.node_lifts k
    set e := chartAt ℂ z0 with he
    set t0 := e z0 with ht0
    set h : ℂ → F.T := fun t => ν0 F b (e.symm t) with hhd
    have hez : e.symm t0 = z0 := e.left_inv (mem_chart_source _ z0)
    have hh0 : h t0 = y0 := by simp only [h, hez, e0, hy0d]
    have htt : t0 ∈ e.target := e.map_source (mem_chart_source _ z0)
    have hes : ContinuousAt e.symm t0 := e.continuousAt_symm htt
    have hhc : ContinuousAt h t0 := (ν0_smooth F b).continuous.continuousAt.comp hes
    have hpunct : ∀ᶠ t in 𝓝[≠] t0, fderiv ℂ Φt (C (h t)) (ξt (C (h t))) = η (C (h t)) := by
      have h1 := D.good_nhds z0
      rw [← hez] at h1
      have h2 := hes.eventually h1
      rw [hez] at h2
      have h3 : ∀ᶠ t in 𝓝 t0, t ∈ e.target := e.open_target.mem_nhds htt
      have h4 : ∀ᶠ t in 𝓝 t0, h t ∈ C.source ∧ C (h t) ∈ U ∧ IsUnit (M (C (h t))) := by
        have h5 := hev
        rw [← hh0] at h5
        exact hhc.eventually h5
      have h6 : ∀ᶠ t in 𝓝[≠] t0, t ≠ t0 := eventually_mem_nhdsWithin.mono fun _ h => h
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds,
        h4.filter_mono nhdsWithin_le_nhds, h6] with t c1 c2 c3 c4
      have hs := c1 fun hc => c4 (by rw [← e.right_inv c2, hc])
      have h7 := sol (h t) c3.1 c3.2.1 c3.2.2 (ν0_proj _) hs
      rw [← h7.2]
      exact h7.1
    have hCh : ContinuousAt (fun t => C (h t)) t0 := by
      have hc := C.continuousAt hy0C
      rw [← hh0] at hc
      exact hc.comp hhc
    have hw : C (h t0) = w0 := by rw [hh0]
    have c1 : ContinuousAt (fderiv ℂ Φt) (C (h t0)) := by
      rw [hw]; exact aΦ'.continuousOn.continuousAt (hUo.mem_nhds hw0)
    have c2 : ContinuousAt ξt (C (h t0)) := by rw [hw]; exact hξc.continuousAt
    have c3 : ContinuousAt η (C (h t0)) := by rw [hw]; exact hηc.continuousAt
    have hLc' : ContinuousAt (fun t => fderiv ℂ Φt (C (h t)) (ξt (C (h t)))) t0 :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := TotalModel g n)
        (F := BaseModel g n × ℂ × ℂ)).continuous.continuousAt.comp
        (f := fun t => (fderiv ℂ Φt (C (h t)), ξt (C (h t))))
        ((c1.comp (f := fun t => C (h t)) hCh).prod (c2.comp (f := fun t => C (h t)) hCh))
    have hR : ContinuousAt (fun t => η (C (h t))) t0 := c3.comp (f := fun t => C (h t)) hCh
    have hEq := tendsto_nhds_unique (hLc'.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hpunct))
    simp only [hw] at hEq
    exact congrArg Prod.fst ((dΦ0 _).symm.trans hEq)
  · filter_upwards [hev] with y hv hyb hs
    exact (sol y hv.1 hv.2.1 hv.2.2 hyb hs).2

/-! ## The global lift -/

/-- The value of the lift at a point of the central fibre. -/
def liftVal {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) (y : F.T) : TotalModel g n :=
  open Classical in
  if y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) then D.liftSm x y
  else if h : ∃ k, y = D.node k then (D.node_extension hadm hh h.choose).choose else 0

theorem liftVal_smooth {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) {y : F.T}
    (hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    D.liftVal hadm hh y = D.liftSm x y := by
  unfold liftVal
  rw [if_pos hs]

theorem liftVal_node {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) (k : Fin D.δ) :
    D.liftVal hadm hh (D.node k) = (D.node_extension hadm hh k).choose := by
  have h : ∃ k', D.node k = D.node k' := ⟨k, rfl⟩
  have hk : h.choose = k := (D.node_inj h.choose_spec).symm
  have key : ∀ k', k' = k →
      (D.node_extension hadm hh k').choose = (D.node_extension hadm hh k).choose := by
    rintro k' rfl
    rfl
  unfold liftVal
  rw [if_neg (D.node_not_smooth k), dif_pos h]
  exact key _ hk

theorem liftVal_disc {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) (i : Fin D.m) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) D.r) :
    D.liftVal hadm hh (D.ψ i z b) = D.liftAt x i z := by
  rw [D.liftVal_smooth hadm hh (D.smooth_psi i (D.ball_sub hz)), D.liftSm_psi hh i hz]

theorem liftVal_contMDiff {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) :
    ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z : Car F b => (⟨ν0 F b z, D.liftVal hadm hh (ν0 F b z)⟩ :
        TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) := by
  intro zb
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨ν0_smooth F b zb, ?_⟩
  have triv : ∀ y1 : F.T, ∀ y ∈ (chartAt (TotalModel g n) y1).source, ∀ h : TotalModel g n,
      (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y1
        ⟨y, h⟩).2 = D.dC y1 y h := by
    intro y1 y hy h
    have hcd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n)
        (chartAt (TotalModel g n) y1) y := mdifferentiableAt_atlas (chart_mem_atlas _ y1) hy
    unfold dC
    rw [TangentBundle.trivializationAt_apply, hcd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ]
    rfl
  have hsrc : ∀ᶠ z in 𝓝 zb, ν0 F b z ∈ (chartAt (TotalModel g n) (ν0 F b zb)).source :=
    (ν0_smooth F b).continuous.continuousAt.preimage_mem_nhds
      ((chartAt (TotalModel g n) (ν0 F b zb)).open_source.mem_nhds (mem_chart_source _ _))
  suffices hmain : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => D.dC (ν0 F b zb) (ν0 F b z) (D.liftVal hadm hh (ν0 F b z))) zb by
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with z hz
    exact triv _ _ hz _
  by_cases hs : ν0 F b zb ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
  · obtain ⟨i, z1, hz1, hψ⟩ := D.exists_disc (ν0_proj zb) hs
    have hz11 := D.ball_sub hz1
    set C := chartAt (TotalModel g n) (ν0 F b zb) with hC
    set ζ : Car F b → ℂ := fun z => D.φ i (ν0 F b z) with hζd
    have hW : ν0 F b zb ∈ D.W i := by rw [← hψ]; exact (D.psi_mem i hz11).1
    have hζ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ζ zb :=
      ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds hW)).comp zb (ν0_smooth F b zb)
    have hζ0 : ζ zb = z1 := by
      show D.φ i (ν0 F b zb) = z1
      rw [← hψ]
      exact (D.psi_mem i hz11).2.2
    set H : ℂ × BaseModel g n → TotalModel g n := fun p => C (D.Ψ i p) with hH
    set gg : ℂ → TotalModel g n := fun z => fderiv ℂ H (z, D.s0) (-(x.w i z), x.v) with hgg
    have hHan : AnalyticAt ℂ H (z1, D.s0) := by
      refine D.analytic_comp C.open_source contMDiffOn_chart i hz11 ?_
      rw [hψ]; exact mem_chart_source _ _
    have hwz : ContDiffAt ℂ ω (x.w i) z1 :=
      (((hadm.1.1 i).analyticOnNhd Metric.isOpen_ball) z1 hz1).contDiffAt
    have hgg_smooth : ContDiffAt ℂ ω gg z1 := by
      have h1 : ContDiffAt ℂ ω (fderiv ℂ H) (z1, D.s0) :=
        hHan.contDiffAt.fderiv_right le_top
      have h2 : ContDiffAt ℂ ω (fun z : ℂ => fderiv ℂ H (z, D.s0)) z1 :=
        h1.comp z1 (contDiffAt_id.prod contDiffAt_const)
      exact h2.clm_apply (hwz.neg.prod contDiffAt_const)
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (gg ∘ ζ) zb := by
      refine ContMDiffAt.comp zb ?_ hζ
      rw [hζ0]
      exact hgg_smooth.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    have hWn : ∀ᶠ z in 𝓝 zb, ν0 F b z ∈ D.W i :=
      (ν0_smooth F b).continuous.continuousAt.preimage_mem_nhds ((D.hW i).1.mem_nhds hW)
    have hrn : ∀ᶠ z in 𝓝 zb, ζ z ∈ Metric.ball (0 : ℂ) D.r := by
      refine hζ.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      rw [hζ0]; exact hz1
    filter_upwards [hWn, hrn, hsrc] with z hW' hr hsc
    have hys : D.ψ i (ζ z) b = ν0 F b z := by
      have h := (D.chart_mem i hW').2
      rwa [ν0_proj] at h
    have hval : D.liftVal hadm hh (ν0 F b z) = D.liftAt x i (ζ z) := by
      rw [← hys]
      exact D.liftVal_disc hadm hh i hr
    rw [hval, Function.comp_apply]
    have hc1 : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) C
        (D.ψ i (ζ z) b) := by
      rw [hys]; exact mdifferentiableAt_atlas (chart_mem_atlas _ _) hsc
    have h4 := D.fderiv_comp_eq (f := C) i (D.ball_sub hr) hc1 (-(x.w i (ζ z)), x.v)
    rw [hys] at h4
    exact h4.symm
  · obtain ⟨k, hk⟩ := D.exists_node (ν0_proj zb) hs
    rw [hk]
    obtain ⟨ξt, h1, h2, -, h4⟩ := (D.node_extension hadm hh k).choose_spec
    have hcont : ContinuousAt (ν0 F b) zb := (ν0_smooth F b).continuous.continuousAt
    have hch : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun z => chartAt (TotalModel g n) (D.node k) (ν0 F b z)) zb := by
      have h5 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
          (chartAt (TotalModel g n) (D.node k)) (ν0 F b zb) := by
        rw [hk]
        exact contMDiffOn_chart.contMDiffAt
          ((chartAt (TotalModel g n) (D.node k)).open_source.mem_nhds (mem_chart_source _ _))
      exact h5.comp zb (ν0_smooth F b zb)
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun z => ξt (chartAt (TotalModel g n) (D.node k) (ν0 F b z))) zb := by
      refine ContMDiffAt.comp zb (g := ξt) ?_ hch
      rw [hk]
      exact h1.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    have h4' : ∀ᶠ z in 𝓝 zb, F.F.proj (ν0 F b z) = b →
        ν0 F b z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        D.dC (D.node k) (ν0 F b z) (D.liftSm x (ν0 F b z))
          = ξt (chartAt (TotalModel g n) (D.node k) (ν0 F b z)) := by
      rw [← hk] at h4 ⊢
      exact hcont.eventually h4
    filter_upwards [D.good_nhds zb, h4'] with z hg h4z
    by_cases hz : z = zb
    · subst hz
      rw [hk, D.liftVal_node, h2]
      exact DFunLike.congr_fun
        (hasMFDerivAt_chart_self (E := TotalModel g n) (D.node k)).mfderiv _
    · have hsm := hg hz
      rw [D.liftVal_smooth hadm hh hsm]
      exact h4z (ν0_proj z) hsm

end NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- A homogeneous solution gives a holomorphic lift of `v` along the central fibre. -/
theorem lift (D : NodalCover F b) (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) :
    ∃ ξ : (F.geom.norm b).surface.carrier → TotalModel g n,
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = x.v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
          (F.F.mark i) b x.v)) ∧
      (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, ∀ z : (F.geom.norm b).surface.carrier,
        ((F.geom.norm b).ν z).val = D.ψ i z' b →
        (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          𝓘(ℂ, TotalModel g n) (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z', b)
            (-(x.w i z'), x.v)) = ξ z) := by
  refine ⟨fun z => D.liftVal hadm hh (ν0 F b z), D.liftVal_contMDiff hadm hh, ?_, ?_, ?_, ?_⟩
  · intro z z' h
    show D.liftVal hadm hh (ν0 F b z) = D.liftVal hadm hh (ν0 F b z')
    rw [show ν0 F b z = ν0 F b z' from congrArg Subtype.val h]
  · intro z
    show D.dP (ν0 F b z) (D.liftVal hadm hh (ν0 F b z)) = x.v
    by_cases hs : ν0 F b z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    · obtain ⟨i, z1, hz1, hψ⟩ := D.exists_disc (ν0_proj z) hs
      rw [← hψ, D.liftVal_disc hadm hh i hz1]
      exact D.proj_tang i (D.ball_sub hz1) _ _
    · obtain ⟨k, hk⟩ := D.exists_node (ν0_proj z) hs
      rw [hk, D.liftVal_node]
      obtain ⟨_, -, -, h3, -⟩ := (D.node_extension hadm hh k).choose_spec
      exact h3
  · intro m z hz
    have hz' : ν0 F b z = F.F.mark m b := hz
    obtain ⟨i, hi, -⟩ := D.hmark m
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.r :=
      Metric.mem_ball_self (by linarith [D.r_lo])
    show D.liftVal hadm hh (ν0 F b z) = _
    rw [hz', ← hi b D.hbV, D.liftVal_disc hadm hh i h0]
    unfold NodalCover.liftAt
    rw [hadm.1.2 i ⟨m, hi⟩, neg_zero]
    exact (D.mark_tang i m hi x.v).symm
  · intro i z' hz' z hz
    have hz1 : ν0 F b z = D.ψ i z' b := hz
    show _ = D.liftVal hadm hh (ν0 F b z)
    rw [hz1, D.liftVal_disc hadm hh i hz']
    exact D.mfderiv_split i (D.ball_sub hz') _ _ _
      (D.mdifferentiableAt_psi i (D.ball_sub hz')).hasMFDerivAt (D.tang i z')
      (D.hasMFDerivAt_disc i (D.ball_sub hz')) (D.hasMFDerivAt_fibre i (D.ball_sub hz'))

/-- Injectivity of the Kodaira–Spencer map kills the base component. -/
theorem base_zero (D : NodalCover F b) (hks : KSInjective F b) (x : Sol D) (hadm : D.Adm x)
    (hh : D.Hom x) : x.v = 0 := by
  obtain ⟨ξ, h1, h2, h3, h4, -⟩ := lift D x hadm hh
  exact hks x.v ξ h1 h2 h3 h4

end NodalLinear

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

end
