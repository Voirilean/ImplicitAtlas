import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.NodeLift

/-!
# Homogeneous solutions glue to a holomorphic lift along the nodal fibre

The product-coordinate tangent formulas are proved on the buffered working cover; actual node lifts are supplied by the separately proved NodeLift module. Their overlap equations identify the same tangent vectors.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin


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

namespace WorkingCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

/-! ## The base chart -/

/-- The base coordinate of the central point. -/
def s0 (_D : WorkingCover F b) : BaseModel g n := chartAt (BaseModel g n) b b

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
def dP (_D : WorkingCover F b) (y : F.T) : TotalModel g n →L[ℂ] BaseModel g n :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y

/-- Derivative of the first node coordinate. -/
def dX (k : Fin D.δ) (y : F.T) : TotalModel g n →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X k) y

/-- Derivative of the second node coordinate. -/
def dY (k : Fin D.δ) (y : F.T) : TotalModel g n →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y k) y

/-- Derivative of the chart centred at `y0`. -/
def dC (_D : WorkingCover F b) (y0 y : F.T) : TotalModel g n →L[ℂ] TotalModel g n :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (chartAt (TotalModel g n) y0) y

/-- The lift has the expected node coordinates. -/
theorem branch_tang {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) {i : Fin D.m} {k : Fin D.δ}
    {z : ℂ} (hz : z ∈ D.Dom i k) :
    D.dX k (D.ψ i z b) (D.liftAt x i z) = -(x.u k (D.X k (D.ψ i z b))) ∧
    D.dY k (D.ψ i z b) (D.liftAt x i z) = -(x.uy k (D.Y k (D.ψ i z b))) := by
  have hz1 := D.ball_sub hz.1
  set fX : ℂ × BaseModel g n → ℂ := fun p => D.X k (D.Ψ i p) with hfX
  set fY : ℂ × BaseModel g n → ℂ := fun p => D.Y k (D.Ψ i p) with hfY
  have aX : AnalyticAt ℂ fX (z, D.s0) := D.analytic_comp (D.hO k) ((D.hX k).mono (D.O_subset k)) i hz1 hz.2
  have aY : AnalyticAt ℂ fY (z, D.s0) := D.analytic_comp (D.hO k) ((D.hY k).mono (D.O_subset k)) i hz1 hz.2
  have mX : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.X k) (D.ψ i z b) :=
    ((D.hX k).contMDiffAt ((D.hOplus k).mem_nhds (D.O_subset k hz.2))).mdifferentiableAt le_top
  have mY : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.Y k) (D.ψ i z b) :=
    ((D.hY k).contMDiffAt ((D.hOplus k).mem_nhds (D.O_subset k hz.2))).mdifferentiableAt le_top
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
    have h2 := D.hprod k _ (D.O_subset k hp)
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
    · exact absurd (D.smooth_psi i hz1) ((D.hns k _ (D.O_subset k hz.2)).2 ⟨hX0, hY0⟩)
    · have hA : z ∈ D.Ay i k := ⟨hz.1, hz.2, hY0⟩
      constructor
      · have h := key (-(x.w i z))
        rw [vX, vY, hX0, zero_mul, zero_add] at h
        rw [hX0, (hadm.2.1 k).2, neg_zero]
        exact (mul_eq_zero.1 h).resolve_left hY0
      · have h := hh.2.2.1 i k z hA
        unfold KSy δy at h
        rw [sY] at h
        have hne := D.deriv_Yb_ne hA
        rw [lin fY, ← dYb.deriv]
        field_simp at h
        show -(x.w i z) * deriv (D.Yb i k) z + fderiv ℂ fY (z, D.s0) (0, x.v)
          = -(x.uy k (D.Yb i k z))
        linear_combination h
  · have hA : z ∈ D.Ax i k := ⟨hz.1, hz.2, hX0⟩
    have hY0 : D.Y k (D.ψ i z b) = 0 := D.Yb_eq_zero hA
    constructor
    · have h := hh.2.1 i k z hA
      unfold KSx δx at h
      rw [sX] at h
      have hne := D.deriv_Xb_ne hA
      rw [lin fX, ← dXb.deriv]
      field_simp at h
      show -(x.w i z) * deriv (D.Xb i k) z + fderiv ℂ fX (z, D.s0) (0, x.v)
        = -(x.u k (D.Xb i k z))
      linear_combination h
    · have h := key (-(x.w i z))
      rw [vX, vY, hY0, zero_mul, add_zero] at h
      rw [hY0, (hadm.2.2 k).2, neg_zero]
      exact (mul_eq_zero.1 h).resolve_left hX0


/-- The derivative in actual product manifold coordinates is the same chart tangent. -/
theorem liftAt_raw (x : Sol D) (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) D.r) :
    D.liftAt x i z =
      (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
        (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z,b) (-(x.w i z),x.v)) := by
  exact (D.mfderiv_split i (D.ball_sub hz) _ _
    (mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
      (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z,b))
    (D.mdifferentiableAt_psi i (D.ball_sub hz)).hasMFDerivAt (D.tang i z)
    (D.hasMFDerivAt_disc i (D.ball_sub hz)) (D.hasMFDerivAt_fibre i (D.ball_sub hz))).symm

/-- The product tangent satisfies all three equations on a node overlap. -/
theorem liftAt_node_eq {x : Sol D} (hadm : D.Adm x) (hh : D.Hom x) {i : Fin D.m} {j : Fin D.δ}
    {z : ℂ} (hz : z ∈ D.Dom i j) : D.LiftEq j x.v x.u x.uy (D.ψ i z b) (D.liftAt x i z) := by
  refine ⟨D.proj_tang i (D.ball_sub hz.1) _ _, ?_⟩
  exact D.branch_tang hadm hh hz

end WorkingCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

theorem global_lift_facts (D : WorkingCover F b) (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) :
    (∃ ξ : F.T → TotalModel g n,
      ContMDiffOn 𝓘(ℂ, TotalModel g n) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun y => (⟨y,ξ y⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) (F.F.proj ⁻¹' {b}) ∧
      (∀ y, F.F.proj y = b →
        (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y (ξ y)) = x.v) ∧
      (∀ i z, z ∈ Metric.ball (0 : ℂ) D.r → ξ (D.ψ i z b) =
        (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n)
          (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z,b) (-(x.w i z),x.v))) ∧
      (∀ j y, y ∈ D.O j → F.F.proj y = b → D.LiftEq j x.v x.u x.uy y (ξ y)) ∧
      (∀ k : Fin n, ξ (F.F.mark k b) = (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark k) b x.v)) ∧
      (ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z : (F.geom.norm b).surface.carrier =>
          (⟨((F.geom.norm b).ν z).val, ξ ((F.geom.norm b).ν z).val⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)))) ∧
    (KSInjective F b → x.v = 0) := by
  classical
  let S : Set F.T := F.F.proj ⁻¹' {b}
  have hnode := (node_lift_facts D).2 x.v x.u x.uy hadm.2.1 hadm.2.2 hh.2.2.2
  choose η hηc hηeq using hnode
  let ξ : F.T → TotalModel g n := fun y =>
    if hp : ∃ p : Fin D.m × ℂ, p.2 ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ p.1 p.2 b = y then
      D.liftSm x y
    else if hj : ∃ j, y ∈ D.O j then η hj.choose y else 0
  have hp (i : Fin D.m) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) D.r) :
      ξ (D.ψ i z b) = D.liftAt x i z := by
    have he : ∃ p : Fin D.m × ℂ, p.2 ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ p.1 p.2 b = D.ψ i z b :=
      ⟨(i,z), hz,rfl⟩
    simpa only [ξ, dif_pos he] using D.liftSm_psi hh i hz
  have hn (j : Fin D.δ) (y : F.T) (hy : y ∈ D.O j) (hb : F.F.proj y = b) : ξ y = η j y := by
    by_cases h : ∃ p : Fin D.m × ℂ, p.2 ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ p.1 p.2 b = y
    · obtain ⟨⟨i,z⟩,hz,he⟩ := h
      have hDom : z ∈ D.Dom i j := ⟨hz, he ▸ hy⟩
      have hEq := D.liftAt_node_eq hadm hh hDom
      rw [he] at hEq
      have heq : ξ y = D.liftAt x i z := he ▸ hp i z hz
      rw [heq]
      exact D.liftEq_unique hy hEq (hηeq j y hy hb)
    · have h' : ∃ j, y ∈ D.O j := ⟨j,hy⟩
      have heq : h'.choose = j := by
        by_contra hne
        exact Set.disjoint_left.1 (D.hdisj _ _ hne) (D.O_subset _ h'.choose_spec) (D.O_subset j hy)
      simp only [ξ, dif_neg h, dif_pos h', heq]
  have hnEq (j : Fin D.δ) (y : F.T) (hy : y ∈ D.O j) (hb : F.F.proj y = b) :
      D.LiftEq j x.v x.u x.uy y (ξ y) := by
    rw [hn j y hy hb]
    exact hηeq j y hy hb
  have hproj (y : F.T) (hb : F.F.proj y = b) :
      (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y (ξ y)) = x.v := by
    rcases D.hcov y hb with ⟨i,z,hz,he⟩ | ⟨j,hy,-,-⟩
    · have hr := Metric.ball_subset_ball (by linarith [D.r_lo] : (1/2:ℝ) ≤ D.r) hz
      rw [← he, hp i z hr]
      exact D.proj_tang i (D.ball_sub hr) _ _
    · exact (hnEq j y hy hb).1
  have hm (k : Fin n) : ξ (F.F.mark k b) = (show TotalModel g n from
      mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark k) b x.v) := by
    obtain ⟨i,hi,-⟩ := D.hmark k
    have hz : (0 : ℂ) ∈ Metric.ball 0 D.r := mem_ball_self (by linarith [D.r_lo])
    have hw := hadm.1.2 i ⟨k,hi⟩
    calc ξ (F.F.mark k b) = D.liftAt x i 0 := by rw [← hi b D.hbV, hp i 0 hz]
      _ = D.tang i 0 (0,x.v) := by simp [WorkingCover.liftAt, hw]
      _ = _ := (D.mark_tang i k hi x.v).symm
  have hξc : ContMDiffOn 𝓘(ℂ, TotalModel g n) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun y => (⟨y,ξ y⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) S := by
    intro y₀ hy₀
    have hb₀ : F.F.proj y₀ = b := hy₀
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    rcases D.hcov y₀ hb₀ with ⟨i,z₀,hz₀,hψ⟩ | ⟨j,hyO,_,_⟩
    · have hr : z₀ ∈ Metric.ball (0 : ℂ) D.r := Metric.ball_subset_ball (by linarith [D.r_lo]) hz₀
      have hz1 := D.ball_sub hr
      set C := chartAt (TotalModel g n) y₀ with hC
      have hWy : y₀ ∈ D.W i := by rw [← hψ]; exact (D.psi_mem i hz1).1
      have hφ0 : D.φ i y₀ = z₀ := by rw [← hψ]; exact (D.psi_mem i hz1).2.2
      have hφ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (D.φ i) y₀ :=
        ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds hWy))
      let H : ℂ × BaseModel g n → TotalModel g n := fun p => C (D.Ψ i p)
      let gg : ℂ → TotalModel g n := fun z => fderiv ℂ H (z,D.s0) (-(x.w i z),x.v)
      have hHan : AnalyticAt ℂ H (z₀,D.s0) := by
        refine D.analytic_comp C.open_source contMDiffOn_chart i hz1 ?_
        rw [hψ]; exact mem_chart_source _ _
      have hwz : ContDiffAt ℂ ω (x.w i) z₀ := (((hadm.1.1 i).analyticOnNhd Metric.isOpen_ball) z₀ hr).contDiffAt
      have hgg : ContDiffAt ℂ ω gg z₀ := by
        have h1 : ContDiffAt ℂ ω (fderiv ℂ H) (z₀,D.s0) := hHan.contDiffAt.fderiv_right le_top
        have h2 : ContDiffAt ℂ ω (fun z : ℂ => fderiv ℂ H (z,D.s0)) z₀ :=
          h1.comp z₀ (contDiffAt_id.prod contDiffAt_const)
        exact h2.clm_apply (hwz.neg.prod contDiffAt_const)
      have hcomp : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (gg ∘ D.φ i) y₀ := by
        refine ContMDiffAt.comp y₀ ?_ hφ
        rw [hφ0]; exact hgg.contMDiffAt
      have hval (y : F.T) (hys : y ∈ S) (hyW : y ∈ D.W i) (hyR : D.φ i y ∈ Metric.ball (0 : ℂ) D.r)
          (hyC : y ∈ C.source) :
          (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y₀ ⟨y,ξ y⟩).2 = (gg ∘ D.φ i) y := by
        have he : D.ψ i (D.φ i y) b = y := by
          have h := (D.chart_mem i hyW).2
          rwa [show F.F.proj y = b from hys] at h
        have hc1 : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) C (D.ψ i (D.φ i y) b) := by
          rw [he]; exact mdifferentiableAt_atlas (chart_mem_atlas _ _) hyC
        have h4 := D.fderiv_comp_eq (f := C) i (D.ball_sub hyR) hc1 (-(x.w i (D.φ i y)),x.v)
        rw [he] at h4
        rw [tangent_trivialization_eq y₀ y hyC, ← he, hp i (D.φ i y) hyR]
        change mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) C (D.ψ i (D.φ i y) b)
          (D.liftAt x i (D.φ i y)) = _
        rw [he]
        exact h4.symm
      refine hcomp.contMDiffWithinAt.congr_of_eventuallyEq ?_ (hval y₀ hy₀ hWy (hφ0 ▸ hr) (mem_chart_source _ _))
      have hWn : ∀ᶠ y in 𝓝 y₀, y ∈ D.W i := (D.hW i).1.mem_nhds hWy
      have hRn : ∀ᶠ y in 𝓝 y₀, D.φ i y ∈ Metric.ball (0 : ℂ) D.r :=
        hφ.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hφ0 ▸ hr))
      have hCn : ∀ᶠ y in 𝓝 y₀, y ∈ C.source := C.open_source.mem_nhds (mem_chart_source _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hWn, mem_nhdsWithin_of_mem_nhds hRn,
        mem_nhdsWithin_of_mem_nhds hCn, self_mem_nhdsWithin] with y ha hb hc hd
      exact hval y hd ha hb hc
    · obtain ⟨U, θ, hUo, hyU, hθ, hU⟩ := D.local_lift hadm.2.1 hadm.2.2 hh.2.2.2 hyO hb₀
      have hval : ∀ y ∈ U, y ∈ D.O j → y ∈ S →
        (trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y₀ ⟨y,ξ y⟩).2 = θ y := by
        intro y hyU' hyO' hyS
        obtain ⟨hys,h,heq,hm⟩ := hU y hyU' hyO' hyS
        have he : ξ y = h := D.liftEq_unique hyO' (hnEq j y hyO' hyS) heq
        rw [tangent_trivialization_eq y₀ y hys, he]
        exact hm
      refine (hθ.contMDiffAt (hUo.mem_nhds hyU)).contMDiffWithinAt.congr_of_eventuallyEq ?_ (hval _ hyU hyO hy₀)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hyU),
        mem_nhdsWithin_of_mem_nhds ((D.hO j).mem_nhds hyO),self_mem_nhdsWithin] with y h1 h2 h3
      exact hval y h1 h2 h3
  have hnorm : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z : (F.geom.norm b).surface.carrier =>
        (⟨((F.geom.norm b).ν z).val, ξ ((F.geom.norm b).ν z).val⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) := by
    apply contMDiffOn_univ.mp
    exact hξc.comp (F.holNorm b).contMDiffOn (fun z _ => ((F.geom.norm b).ν z).2)
  refine ⟨⟨ξ,hξc,hproj,fun i z hz => (hp i z hz).trans (D.liftAt_raw x i hz), hnEq, hm, hnorm⟩, ?_⟩
  intro hKS
  apply hKS x.v (fun z => ξ ((F.geom.norm b).ν z).val) hnorm
  · intro z z' h
    exact congrArg ξ (congrArg Subtype.val h)
  · intro z
    exact hproj _ ((F.geom.norm b).ν z).2
  · intro k z hz
    rw [hz]
    exact hm k
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
