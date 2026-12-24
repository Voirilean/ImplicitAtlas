import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Chart calculus for the linearised Cousin problem

A finite cover of the central fibre of a curve family by product charts `ψ i : disc × V → T`, the
transition functions `G i j = φ j ∘ ψ i (·, b)` and the Kodaira–Spencer cochain.  All derivatives
are reduced to the derivative `tang i z` of `(z, s) ↦ ψ i z (chart_b⁻¹ s)` at `(z, chart_b b)`.

Pardon, arXiv:1309.2370, §9.2 and Appendix B.1.3; Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

variable {g n : ℕ}

/-- The chart data of the linearised Cousin problem. -/
structure Cover (F : CurveFamilyData g n) (b : F.B) where
  m : ℕ
  V : Set F.B
  W : Fin m → Set F.T
  φ : Fin m → F.T → ℂ
  ψ : Fin m → ℂ → F.B → F.T
  hV : IsOpen V
  hb : b ∈ V
  hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)
  cov : ∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y
  mks : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
      ∀ j, j ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j
  r : ℝ
  r_lo : 3/4 ≤ r
  r_hi : r < 1

namespace Cover

variable {F : CurveFamilyData g n} {b : F.B} (D : Cover F b)

/-- The overlap of the two central discs, in the coordinate of the first. -/
def O (i j : Fin D.m) : Set ℂ :=
  {z | z ∈ Metric.ball (0 : ℂ) D.r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) D.r, D.ψ j z' b = D.ψ i z b}

/-- The transition function on the central fibre. -/
def G (i j : Fin D.m) (z : ℂ) : ℂ := D.φ j (D.ψ i z b)

/-- The Kodaira–Spencer cochain. -/
def KS (i j : Fin D.m) (v : BaseModel g n) (z : ℂ) : ℂ :=
  (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v) /
    deriv (D.G i j) z

/-- The Čech coboundary of a vertical cochain. -/
def δ (w : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ) : ℂ :=
  w j (D.G i j z) / deriv (D.G i j) z - w i z

/-- Holomorphic vertical cochains vanishing at the marks. -/
def VF (w : Fin D.m → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) D.r)) ∧
  (∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → w i 0 = 0)

/-- The domain of the transition function in the open unit disc. -/
def Dom (i j : Fin D.m) : Set ℂ := {z | z ∈ Metric.ball (0 : ℂ) 1 ∧ D.ψ i z b ∈ D.W j}

theorem ball_sub : Metric.ball (0 : ℂ) D.r ⊆ Metric.ball (0 : ℂ) 1 :=
  Metric.ball_subset_ball D.r_hi.le

theorem half_lt : (1 : ℝ) / 2 < D.r := by linarith [D.r_lo]

theorem half_sub : Metric.closedBall (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) D.r :=
  Metric.closedBall_subset_ball D.half_lt

theorem zero_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.r :=
  Metric.mem_ball_self (by linarith [D.r_lo])

theorem psi_mem (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    D.ψ i z b ∈ D.W i ∧ F.F.proj (D.ψ i z b) = b ∧ D.φ i (D.ψ i z b) = z :=
  (D.hW i).2.2.2.2.1 z hz b D.hb

theorem chart_mem (i : Fin D.m) {y : F.T} (hy : y ∈ D.W i) :
    D.φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ D.ψ i (D.φ i y) (F.F.proj y) = y :=
  (D.hW i).2.2.2.2.2 y hy

theorem G_self (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : D.G i i z = z :=
  (D.psi_mem i hz).2.2

/-- Facts about a point of the domain of `G i j`. -/
theorem dom_spec {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) :
    D.G i j z ∈ Metric.ball (0 : ℂ) 1 ∧ D.ψ j (D.G i j z) b = D.ψ i z b := by
  have h := D.chart_mem j hz.2
  rw [(D.psi_mem i hz.1).2.1] at h
  exact h

theorem dom_symm {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) :
    D.G i j z ∈ D.Dom j i ∧ D.G j i (D.G i j z) = z := by
  obtain ⟨h1, h2⟩ := D.dom_spec hz
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · rw [h2]; exact (D.psi_mem i hz.1).1
  · show D.φ i (D.ψ j (D.G i j z) b) = z
    rw [h2]; exact (D.psi_mem i hz.1).2.2

theorem dom_trans {i j k : Fin D.m} {z : ℂ} (hij : z ∈ D.Dom i j) (hik : z ∈ D.Dom i k) :
    D.G i j z ∈ D.Dom j k ∧ D.G j k (D.G i j z) = D.G i k z := by
  obtain ⟨h1, h2⟩ := D.dom_spec hij
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · rw [h2]; exact hik.2
  · show D.φ k (D.ψ j (D.G i j z) b) = D.φ k (D.ψ i z b)
    rw [h2]

theorem mem_O_iff {i j : Fin D.m} {z : ℂ} :
    z ∈ D.O i j ↔ z ∈ Metric.ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.W j ∧
      D.G i j z ∈ Metric.ball (0 : ℂ) D.r := by
  constructor
  · rintro ⟨hz, z', hz', h⟩
    have hz'1 := D.ball_sub hz'
    refine ⟨hz, h ▸ (D.psi_mem j hz'1).1, ?_⟩
    show D.φ j (D.ψ i z b) ∈ _
    rw [← h, (D.psi_mem j hz'1).2.2]
    exact hz'
  · rintro ⟨hz, hW, hG⟩
    exact ⟨hz, D.G i j z, hG, (D.dom_spec ⟨D.ball_sub hz, hW⟩).2⟩

theorem O_dom {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.O i j) : z ∈ D.Dom i j :=
  ⟨D.ball_sub (D.mem_O_iff.1 hz).1, (D.mem_O_iff.1 hz).2.1⟩

theorem mem_O_self (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) D.r) : z ∈ D.O i i :=
  ⟨hz, z, hz, rfl⟩

/-! ## The base chart -/

/-- The base coordinate of the central point. -/
def s0 (_D : Cover F b) : BaseModel g n := chartAt (BaseModel g n) b b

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
  ⟨hz, D.s0_mem, by rw [mem_preimage, D.symm_s0]; exact D.hb⟩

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

theorem Ψ_cont (i : Fin D.m) {p : ℂ × BaseModel g n} (hp : p ∈ D.good) :
    ContinuousAt (D.Ψ i) p :=
  (D.Ψ_mdiff i hp).continuousAt

theorem psi_cont (i : Fin D.m) : ContinuousOn (fun z => D.ψ i z b) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have h : ContinuousAt (fun z : ℂ => D.Ψ i (z, D.s0)) z :=
    ContinuousAt.comp (g := D.Ψ i) (D.Ψ_cont i (D.mem_good hz))
      (continuousAt_id.prod continuousAt_const)
  exact h.congr (Eventually.of_forall fun w => D.Ψ_s0 i w)

theorem isOpen_Dom (i j : Fin D.m) : IsOpen (D.Dom i j) := by
  exact (D.psi_cont i).isOpen_inter_preimage Metric.isOpen_ball (D.hW j).1

theorem isOpen_O (i j : Fin D.m) : IsOpen (D.O i j) := by
  have hc : ContinuousOn (D.G i j) (D.Dom i j) := by
    refine (D.hW j).2.2.1.continuousOn.comp ((D.psi_cont i).mono fun z hz => hz.1) ?_
    exact fun z hz => hz.2
  have h : IsOpen (D.Dom i j ∩ D.G i j ⁻¹' Metric.ball (0 : ℂ) D.r) :=
    hc.isOpen_inter_preimage (D.isOpen_Dom i j) Metric.isOpen_ball
  have he : D.O i j = Metric.ball (0 : ℂ) D.r ∩
      (D.Dom i j ∩ D.G i j ⁻¹' Metric.ball (0 : ℂ) D.r) := by
    ext z
    rw [D.mem_O_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, ⟨D.ball_sub h1, h2⟩, h3⟩
    · rintro ⟨h1, ⟨_, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  rw [he]
  exact Metric.isOpen_ball.inter h

/-! ## Analytic representatives -/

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

/-- The transition function in two variables. -/
def Φ (i j : Fin D.m) (p : ℂ × BaseModel g n) : ℂ := D.φ j (D.Ψ i p)

theorem Φ_analytic {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) :
    AnalyticAt ℂ (D.Φ i j) (z, D.s0) :=
  D.analytic_comp (D.hW j).1 (D.hW j).2.2.1 i hz.1 hz.2

theorem Φ_s0 (i j : Fin D.m) (z : ℂ) : D.Φ i j (z, D.s0) = D.G i j z := by
  show D.φ j (D.Ψ i (z, D.s0)) = _
  rw [D.Ψ_s0]
  rfl

theorem hasDerivAt_G {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) :
    HasDerivAt (D.G i j) (fderiv ℂ (D.Φ i j) (z, D.s0) (1, 0)) z := by
  have h1 : HasDerivAt (fun w : ℂ => (w, D.s0)) ((1 : ℂ), (0 : BaseModel g n)) z :=
    (hasDerivAt_id z).prod (hasDerivAt_const z D.s0)
  have h2 := ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).comp_hasDerivAt z h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (D.Φ_s0 i j w).symm)

theorem G_analytic {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) : AnalyticAt ℂ (D.G i j) z :=
  (show DifferentiableOn ℂ (D.G i j) (D.Dom i j) from fun w hw =>
    (D.hasDerivAt_G hw).differentiableAt.differentiableWithinAt).analyticAt
    ((D.isOpen_Dom i j).mem_nhds hz)

theorem KS_mf_eq {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) (v : BaseModel g n) :
    (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v)
      = fderiv ℂ (D.Φ i j) (z, D.s0) (0, v) := by
  have h1 : HasFDerivAt (fun s : BaseModel g n => ((z, s) : ℂ × BaseModel g n))
      (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n)) D.s0 :=
    hasFDerivAt_prod_mk_right z D.s0
  have h2 : HasFDerivAt (fun s => D.Φ i j (z, s))
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) D.s0 :=
    ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).comp D.s0 h1
  have h3 : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).comp (ContinuousLinearMap.inr ℂ ℂ (BaseModel g n))) := by
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s => D.Φ i j (z, chartAt (BaseModel g n) b s)) b :=
        ContinuousAt.comp (g := fun s => D.Φ i j (z, s)) h2.continuousAt
          ((chartAt (BaseModel g n) b).continuousAt (mem_chart_source _ b))
      refine hc.congr ?_
      filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
        with s hs
      show D.φ j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s))) = _
      rw [(chartAt (BaseModel g n) b).left_inv hs]
    · simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, hasFDerivWithinAt_univ]
      exact h2
  rw [h3.mfderiv]
  rfl

theorem KS_eq {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) (v : BaseModel g n) :
    D.KS i j v z = fderiv ℂ (D.Φ i j) (z, D.s0) (0, v) / deriv (D.G i j) z := by
  unfold KS
  rw [D.KS_mf_eq hz v]

theorem KS_add (i j : Fin D.m) (v v' : BaseModel g n) (z : ℂ) :
    D.KS i j (v + v') z = D.KS i j v z + D.KS i j v' z := by
  unfold KS
  rw [← add_div]
  congr 1
  exact map_add (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b) v v'

theorem KS_smul (i j : Fin D.m) (c : ℂ) (v : BaseModel g n) (z : ℂ) :
    D.KS i j (c • v) z = c * D.KS i j v z := by
  unfold KS
  rw [← mul_div_assoc]
  congr 1
  exact map_smul (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b) c v

/-! ## Overlaps -/

theorem Ψ_overlap {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) :
    D.Ψ i =ᶠ[𝓝 (z, D.s0)] fun p => D.Ψ j (D.Φ i j p, p.2) := by
  have hg := D.mem_good hz.1
  have h : ∀ᶠ p in 𝓝 (z, D.s0), D.Ψ i p ∈ D.W j := by
    refine (D.Ψ_cont i hg).preimage_mem_nhds ((D.hW j).1.mem_nhds ?_)
    rw [D.Ψ_s0]; exact hz.2
  filter_upwards [h, D.isOpen_good.mem_nhds hg] with p hp hpg
  have hproj : F.F.proj (D.Ψ i p) = (chartAt (BaseModel g n) b).symm p.2 :=
    ((D.hW i).2.2.2.2.1 p.1 hpg.1 _ hpg.2.2).2.1
  have h2 := (D.chart_mem j hp).2
  rw [hproj] at h2
  exact h2.symm

/-- The derivative of `Ψ i` at a point of the central fibre. -/
def tang (i : Fin D.m) (z : ℂ) : (ℂ × BaseModel g n) →L[ℂ] TotalModel g n :=
  mfderiv 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ i) (z, D.s0)

/-- The change of variables on tangent vectors over an overlap. -/
theorem tang_overlap {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) (u : ℂ) (v : BaseModel g n) :
    D.tang i z (u, v) = D.tang j (D.G i j z) (fderiv ℂ (D.Φ i j) (z, D.s0) (u, v), v) := by
  have hΦ : HasFDerivAt (fun p => (D.Φ i j p, p.2))
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).prod (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)))
      (z, D.s0) :=
    ((D.Φ_analytic hz).differentiableAt.hasFDerivAt).prod hasFDerivAt_snd
  have hbase : (D.Φ i j (z, D.s0), D.s0) = (D.G i j z, D.s0) := by rw [D.Φ_s0]
  have hΨ : MDifferentiableAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ j)
      (D.Φ i j (z, D.s0), D.s0) := by
    rw [hbase]
    exact D.Ψ_mdiff j (D.mem_good (D.dom_spec hz).1)
  have hc := hΨ.hasMFDerivAt.comp (z, D.s0) hΦ.hasMFDerivAt
  have h := (hc.congr_of_eventuallyEq (D.Ψ_overlap hz)).mfderiv
  have h' := DFunLike.congr_fun h (u, v)
  have h2 : D.tang i z (u, v) = mfderiv 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) (D.Ψ j)
      (D.Φ i j (z, D.s0), D.s0) (fderiv ℂ (D.Φ i j) (z, D.s0) (u, v), v) := h'
  rw [h2]
  unfold tang
  rw [D.Φ_s0]
  rfl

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

theorem G_deriv_self (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (D.G i i) z = 1 := by
  have h : D.G i i =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact D.G_self i hw
  rw [h.deriv_eq, deriv_id]

theorem deriv_G_comp {i j k : Fin D.m} {z : ℂ} (hij : z ∈ D.Dom i j) (hik : z ∈ D.Dom i k) :
    deriv (D.G i k) z = deriv (D.G j k) (D.G i j z) * deriv (D.G i j) z := by
  have h : D.G i k =ᶠ[𝓝 z] D.G j k ∘ D.G i j := by
    filter_upwards [(D.isOpen_Dom i j).mem_nhds hij, (D.isOpen_Dom i k).mem_nhds hik]
      with w h1 h2
    exact (D.dom_trans h1 h2).2.symm
  rw [h.deriv_eq]
  exact deriv.comp z (D.G_analytic (D.dom_trans hij hik).1).differentiableAt
    (D.G_analytic hij).differentiableAt

theorem G_deriv_ne {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) : deriv (D.G i j) z ≠ 0 := by
  have hii : z ∈ D.Dom i i := ⟨hz.1, (D.psi_mem i hz.1).1⟩
  have h := D.deriv_G_comp hz hii
  rw [D.G_deriv_self i hz.1] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero h

/-- The `u`- and `v`-parts of the derivative of the transition function. -/
theorem fderiv_Φ {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) (u : ℂ) (v : BaseModel g n) :
    fderiv ℂ (D.Φ i j) (z, D.s0) (u, v) = deriv (D.G i j) z * (u + D.KS i j v z) := by
  have h1 : (u, v) = u • ((1 : ℂ), (0 : BaseModel g n)) + ((0 : ℂ), v) := by
    simp
  have h2 : fderiv ℂ (D.Φ i j) (z, D.s0) (1, 0) = deriv (D.G i j) z :=
    (D.hasDerivAt_G hz).deriv.symm
  have h3 : fderiv ℂ (D.Φ i j) (z, D.s0) (0, v) = deriv (D.G i j) z * D.KS i j v z := by
    rw [D.KS_eq hz, mul_div_cancel₀ _ (D.G_deriv_ne hz)]
  rw [h1, map_add, map_smul, h2, h3, smul_eq_mul]
  ring

theorem tang_overlap' {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Dom i j) (u : ℂ) (v : BaseModel g n) :
    D.tang i z (u, v) =
      D.tang j (D.G i j z) (deriv (D.G i j) z * (u + D.KS i j v z), v) := by
  rw [D.tang_overlap hz u v, D.fderiv_Φ hz]

/-- The Kodaira–Spencer cochain is a Čech cocycle. -/
theorem KS_cocycle {i j k : Fin D.m} {z : ℂ} (hij : z ∈ D.Dom i j) (hik : z ∈ D.Dom i k)
    (v : BaseModel g n) :
    D.KS i k v z = D.KS i j v z + D.KS j k v (D.G i j z) / deriv (D.G i j) z := by
  have hjk := (D.dom_trans hij hik).1
  have h : D.Φ i k =ᶠ[𝓝 (z, D.s0)] fun p => D.φ k (D.Ψ j (D.Φ i j p, p.2)) := by
    filter_upwards [D.Ψ_overlap hij] with p hp
    show D.φ k (D.Ψ i p) = _
    rw [hp]
  have hΦ : HasFDerivAt (fun p => (D.Φ i j p, p.2))
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).prod (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n)))
      (z, D.s0) :=
    ((D.Φ_analytic hij).differentiableAt.hasFDerivAt).prod hasFDerivAt_snd
  have hbase : (D.Φ i j (z, D.s0), D.s0) = (D.G i j z, D.s0) := by rw [D.Φ_s0]
  have hout : HasFDerivAt (D.Φ j k) (fderiv ℂ (D.Φ j k) (D.G i j z, D.s0))
      (D.Φ i j (z, D.s0), D.s0) := by
    rw [hbase]
    exact (D.Φ_analytic hjk).differentiableAt.hasFDerivAt
  have hc := hout.comp (z, D.s0) hΦ
  have h2 := (hc.congr_of_eventuallyEq h).fderiv
  have h3 := DFunLike.congr_fun h2 ((0 : ℂ), v)
  rw [D.fderiv_Φ hik] at h3
  have h4 : ((fderiv ℂ (D.Φ j k) (D.G i j z, D.s0)).comp
      ((fderiv ℂ (D.Φ i j) (z, D.s0)).prod (ContinuousLinearMap.snd ℂ ℂ (BaseModel g n))))
      ((0 : ℂ), v)
      = fderiv ℂ (D.Φ j k) (D.G i j z, D.s0) (fderiv ℂ (D.Φ i j) (z, D.s0) (0, v), v) := rfl
  rw [h4, D.fderiv_Φ hij, D.fderiv_Φ hjk, zero_add, zero_add] at h3
  have e1 := D.G_deriv_ne hij
  have e2 := D.G_deriv_ne hjk
  have e3 := D.deriv_G_comp hij hik
  rw [e3] at h3
  have h5 : deriv (D.G i j) z * D.KS i k v z =
      deriv (D.G i j) z * D.KS i j v z + D.KS j k v (D.G i j z) := by
    apply mul_left_cancel₀ e2
    rw [← mul_assoc]
    exact h3
  field_simp
  linear_combination h5

end Cover

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

end
