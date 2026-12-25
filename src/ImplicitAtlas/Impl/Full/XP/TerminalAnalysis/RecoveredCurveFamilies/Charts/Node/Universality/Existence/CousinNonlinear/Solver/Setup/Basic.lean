import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.SetupDefs
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Solve
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Basic

/-!
# Construction of the abstract nodal Cousin datum from the matched charts

Given a buffered nodal cover `D : WorkingCover F b` of the first family, the matched node and
product chart data of the second family, and the linearised solvability hypothesis `hlin`, this
file constructs the abstract datum `ND : NodalDatum (BaseModel g n) D.m D.δ` and proves that it is
linearly solvable.

The construction follows the reduction of the smooth case
(`Smooth/Universality/Cousin/Nonlinear/Reduce/Basic.lean`), with the node coordinates
`x, y, x', y'`, the smoothing parameters `τ, τ'` and the nodal domains `Nm, Nc` added.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.SolveAux
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver

/-! ## General analytic helpers -/

section General

/-- An affine shift of the base variable preserves analyticity. -/
theorem analyticAt_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ × E → ℂ} {z : ℂ} {s0 : E} (hG : AnalyticAt ℂ G (z, s0)) :
    AnalyticAt ℂ (fun p : ℂ × E => G (p.1, s0 + p.2)) (z, 0) := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => p.1) (z, (0 : E)) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × E => s0 + p.2) (z, (0 : E)) := by
    have h := (analyticAt_const (v := s0)).add (analyticAt_snd : AnalyticAt ℂ (fun p : ℂ × E => p.2) (z, 0))
    simpa using h
  let T : ℂ × E → ℂ × E := fun p => (p.1, s0 + p.2)
  have hT : AnalyticAt ℂ T (z, 0) := h1.prod h2
  have hTval : T (z, 0) = (z, s0) := by simp [T]
  have hG' : AnalyticAt ℂ G (T (z, 0)) := by rw [hTval]; exact hG
  have hc := hG'.comp hT
  simpa [T, Function.comp] using hc

/-- Reading a jointly smooth function of the product model as a function on a normed product. -/
theorem contDiffOn_of_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ × E → ℂ} {s : Set (ℂ × E)}
    (hh : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ω h s) : ContDiffOn ℂ ω h s := by
  have e : ContMDiff 𝓘(ℂ, ℂ × E) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) ω (fun p : ℂ × E => (p.1, p.2)) :=
    (contDiff_fst.contMDiff).prod_mk contDiff_snd.contMDiff
  exact contMDiffOn_iff_contDiffOn.1 (hh.comp e.contMDiffOn fun _ hp => hp)

/-- The converse reading. -/
theorem contMDiffOn_prod_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : ℂ × E → ℂ} {s : Set (ℂ × E)} (hh : ContDiffOn ℂ ω h s) :
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ω h s := by
  have e : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ × E) ω (fun p : ℂ × E => (p.1, p.2)) :=
    contMDiff_fst.prod_mk_space contMDiff_snd
  exact (contMDiffOn_iff_contDiffOn.2 hh).comp e.contMDiffOn fun _ hp => hp

end General

/-! ## Base coordinates of the second family -/

section QCoord

variable {g n : ℕ} (Q : CurveFamilyData g n) (c : Q.B)

theorem contMDiffOn_coordQ :
    ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (coord Q c)
      ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) :=
  (contMDiffOn_extChartAt_symm c).comp
    ((contDiff_id.add contDiff_const).contMDiff).contMDiffOn fun _ hs => hs

theorem zero_mem_coordQ :
    (0 : BaseModel g n) + extChartAt 𝓘(ℂ, BaseModel g n) c c ∈
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target := by
  rw [zero_add]
  exact mem_extChartAt_target c

theorem eventually_coordQ {V' : Set Q.B} (hV' : IsOpen V') (hcV' : c ∈ V') :
    ∀ᶠ s in 𝓝 (0 : BaseModel g n),
      s + extChartAt 𝓘(ℂ, BaseModel g n) c c ∈ (extChartAt 𝓘(ℂ, BaseModel g n) c).target ∧
        coord Q c s ∈ V' := by
  have h0 : (0 : BaseModel g n) ∈ (fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target := zero_mem_coordQ Q c
  have ho : IsOpen ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target) :=
    (isOpen_extChartAt_target c).preimage (continuous_id.add continuous_const)
  have hc : ContinuousAt (coord Q c) 0 :=
    (contMDiffOn_coordQ Q c).continuousOn.continuousAt (ho.mem_nhds h0)
  refine Filter.Eventually.and (ho.mem_nhds h0) (hc.preimage_mem_nhds (hV'.mem_nhds ?_))
  rw [coord_zero]
  exact hcV'

variable {Q c}

theorem eventually_coordQ_mem {V' : Set Q.B} (hV' : IsOpen V') (hcV' : c ∈ V') :
    ∀ᶠ s in 𝓝 (0 : BaseModel g n), coord Q c s ∈ V' :=
  (eventually_coordQ Q c hV' hcV').mono fun _ h => h.2


theorem contMDiffOn_Ψ' (hV' : IsOpen V') {m : ℕ} {i : Fin m}
    {ψ' : Fin m → ℂ → Q.B → Q.T}
    (hψ' : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × Q.B => ψ' i p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V')) :
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × BaseModel g n => ψ' i p.1 (coord Q c p.2))
      (ball (0 : ℂ) 1 ×ˢ (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' V')) := by
  set Dq : Set (BaseModel g n) := ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
    (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' V' with hDq
  have h1 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
      (fun p : ℂ × BaseModel g n => p.1) (ball (0 : ℂ) 1 ×ˢ Dq) := contMDiffOn_fst
  have h2 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, BaseModel g n) ω
      (fun p : ℂ × BaseModel g n => coord Q c p.2) (ball (0 : ℂ) 1 ×ˢ Dq) :=
    (contMDiffOn_coordQ Q c).comp contMDiffOn_snd fun _ hp => hp.2.1
  exact hψ'.comp (h1.prod_mk h2) fun _ hp => ⟨hp.1, hp.2.2⟩

theorem isOpen_domainQ (hV' : IsOpen V') :
    IsOpen (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' V') :=
  (contMDiffOn_coordQ Q c).continuousOn.isOpen_inter_preimage
    ((isOpen_extChartAt_target c).preimage (continuous_id.add continuous_const)) hV'

theorem continuousAt_Ψ' {m : ℕ} {i : Fin m} {ψ' : Fin m → ℂ → Q.B → Q.T}
    (hV' : IsOpen V') (hcV' : c ∈ V')
    (hψ' : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × Q.B => ψ' i p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V'))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : ℂ × BaseModel g n => ψ' i p.1 (coord Q c p.2)) (z, 0) := by
  refine (contMDiffOn_Ψ' hV' hψ').continuousOn.continuousAt
    ((isOpen_ball.prod (isOpen_domainQ (Q := Q) (c := c) hV')).mem_nhds ⟨hz, zero_mem_coordQ Q c, ?_⟩)
  change coord Q c 0 ∈ V'
  rw [coord_zero]
  exact hcV'

/-- Analyticity of a holomorphic function of `Q.T` composed with a product chart in centred
base coordinates. -/
theorem analyticAt_compQ {m : ℕ} {i : Fin m} {ψ' : Fin m → ℂ → Q.B → Q.T}
    (hV' : IsOpen V') (hcV' : c ∈ V')
    (hψ' : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × Q.B => ψ' i p.1 p.2) (ball (0 : ℂ) 1 ×ˢ V'))
    {U : Set Q.T} (hU : IsOpen U) {f : Q.T → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω f U)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzU : ψ' i z c ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × BaseModel g n => f (ψ' i p.1 (coord Q c p.2))) (z, 0) := by
  set S : Set (ℂ × BaseModel g n) := ball (0 : ℂ) 1 ×ˢ
    (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' V') with hS
  have hopen : IsOpen (S ∩ (fun p : ℂ × BaseModel g n => ψ' i p.1 (coord Q c p.2)) ⁻¹' U) :=
    (contMDiffOn_Ψ' hV' hψ').continuousOn.isOpen_inter_preimage
      (isOpen_ball.prod (isOpen_domainQ (Q := Q) (c := c) hV')) hU
  have hp : (z, (0 : BaseModel g n)) ∈
      S ∩ (fun p : ℂ × BaseModel g n => ψ' i p.1 (coord Q c p.2)) ⁻¹' U := by
    refine ⟨⟨hz, zero_mem_coordQ Q c, ?_⟩, ?_⟩
    · change coord Q c 0 ∈ V'
      rw [coord_zero]; exact hcV'
    · change ψ' i z (coord Q c 0) ∈ U
      rw [coord_zero]; exact hzU
  have hcomp : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
      (fun p : ℂ × BaseModel g n => f (ψ' i p.1 (coord Q c p.2)))
      (S ∩ (fun p : ℂ × BaseModel g n => ψ' i p.1 (coord Q c p.2)) ⁻¹' U) :=
    hf.comp ((contMDiffOn_Ψ' hV' hψ').mono inter_subset_left) fun _ hp => hp.2
  exact ((contDiffOn_of_prod hcomp).contDiffAt (hopen.mem_nhds hp)).analyticAt

end QCoord

/-! ## Chart comparison between the two families at the central fibre -/

section Match

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} {Q : CurveFamilyData g n} {c : Q.B}
  {e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val}

theorem exists_realise {F : CurveFamilyData g n} {b : F.B} (y : F.T) (hy : F.F.proj y = b) :
    ∃ x : (F.obj b).val.curve.C, (F.realise b x).val = y :=
  ⟨(F.realise b).symm ⟨y, hy⟩, by rw [Homeomorph.apply_symm_apply]⟩

/-- The two base charts agree at the centre. -/
theorem chartAt_eq_extChartAt (b : F.B) :
    (chartAt (BaseModel g n) b).target = (extChartAt 𝓘(ℂ, BaseModel g n) b).target ∧
      ∀ s, (chartAt (BaseModel g n) b).symm s = (extChartAt 𝓘(ℂ, BaseModel g n) b).symm s := by
  have ht : (chartAt (BaseModel g n) b).target = (extChartAt 𝓘(ℂ, BaseModel g n) b).target := by
    rw [extChartAt_target]
    simp
  refine ⟨ht, fun s => ?_⟩
  have h := congrFun (extChartAt_coe_symm (I := 𝓘(ℂ, BaseModel g n)) b) s
  simpa using h.symm

end Match

/-! ## Working cover charts: relaxed analyticity, overlap and derivative facts -/

section FSide

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem contMDiffOn_chartAt_symm :
    ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b).target := by
  have h : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (extChartAt 𝓘(ℂ, BaseModel g n) b).symm (extChartAt 𝓘(ℂ, BaseModel g n) b).target :=
    contMDiffOn_extChartAt_symm (n := ω) b
  have ht := (chartAt_eq_extChartAt (g := g) (n := n) b).1
  have hs := (chartAt_eq_extChartAt (g := g) (n := n) b).2
  have hfun : (⇑(chartAt (BaseModel g n) b).symm : BaseModel g n → F.B) =
      ⇑(extChartAt 𝓘(ℂ, BaseModel g n) b).symm := funext hs
  rw [← ht, ← hfun] at h
  exact h

theorem analytic_Φ {i j : Fin D.m} {z : ℂ} (hz1 : z ∈ ball (0 : ℂ) 1)
    (hzW : D.ψ i z b ∈ D.W j) :
    AnalyticAt ℂ (D.Φ i j) (z, D.s0) :=
  D.analytic_comp (D.hW j).1 (D.hW j).2.2.1 i hz1 hzW

theorem Ψ_overlap' {i j : Fin D.m} {z : ℂ} (hz1 : z ∈ ball (0 : ℂ) 1)
    (hzW : D.ψ i z b ∈ D.W j) :
    D.Ψ i =ᶠ[𝓝 (z, D.s0)] fun p => D.Ψ j (D.Φ i j p, p.2) := by
  have hg := D.mem_good hz1
  have h : ∀ᶠ p in 𝓝 (z, D.s0), D.Ψ i p ∈ D.W j := by
    refine (D.Ψ_mdiff i hg).continuousAt.preimage_mem_nhds ((D.hW j).1.mem_nhds ?_)
    rw [D.Ψ_s0]
    exact hzW
  filter_upwards [h, D.isOpen_good.mem_nhds hg] with p hp hpg
  have hproj : F.F.proj (D.Ψ i p) = (chartAt (BaseModel g n) b).symm p.2 :=
    ((D.hW i).2.2.2.2.1 p.1 hpg.1 _ hpg.2.2).2.1
  have h2 := (D.chart_mem j hp).2
  rw [hproj] at h2
  exact h2.symm

theorem fderiv_shift_Φ {G : ℂ × BaseModel g n → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℂ G (z, D.s0)) (v : BaseModel g n) :
    fderiv ℂ (fun s : BaseModel g n => G (z, D.s0 + s)) 0 v =
      fderiv ℂ G (z, D.s0) (0, v) := by
  have h2' : HasFDerivAt (fun s : BaseModel g n => D.s0 + s)
      (ContinuousLinearMap.id ℂ (BaseModel g n)) 0 := by
    simpa using (hasFDerivAt_id (𝕜 := ℂ) (0 : BaseModel g n)).const_add D.s0
  have hT : HasFDerivAt (fun s : BaseModel g n => ((z, D.s0 + s) : ℂ × BaseModel g n))
      ((0 : BaseModel g n →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (BaseModel g n))) 0 :=
    (hasFDerivAt_const (z : ℂ) (0 : BaseModel g n)).prod h2'
  have hG0 : HasFDerivAt G (fderiv ℂ G (z, D.s0))
      ((fun s : BaseModel g n => ((z, D.s0 + s) : ℂ × BaseModel g n)) 0) := by
    simpa using hG.hasFDerivAt
  have hc := hG0.comp 0 hT
  change fderiv ℂ (G ∘ fun s : BaseModel g n => ((z, D.s0 + s) : ℂ × BaseModel g n)) 0 v = _
  rw [hc.fderiv]
  simp [ContinuousLinearMap.prod_apply]

theorem mfderiv_eq_fderiv_shift_Φ {i j : Fin D.m} {z : ℂ} (hz1 : z ∈ ball (0 : ℂ) 1)
    (hzW : D.ψ i z b ∈ D.W j) (v : BaseModel g n) :
    fderiv ℂ (fun s : BaseModel g n => D.Φ i j (z, D.s0 + s)) 0 v =
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v) := by
  rw [fderiv_shift_Φ D (analytic_Φ D hz1 hzW).differentiableAt v]
  refine (D.mf_slice (analytic_Φ D hz1 hzW).differentiableAt ?_ v).symm
  filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
    with s hs
  show D.φ j (D.ψ i z s) =
    D.φ j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
  rw [(chartAt (BaseModel g n) b).left_inv hs]

theorem analytic_Ξx {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz1 : z ∈ ball (0 : ℂ) 1)
    (hzW : D.ψ i z b ∈ D.Oplus j) :
    AnalyticAt ℂ (Ξx D i j) (z, D.s0) :=
  D.analytic_comp (D.hOplus j) (D.hX j) i hz1 hzW

theorem analytic_Ξy {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz1 : z ∈ ball (0 : ℂ) 1)
    (hzW : D.ψ i z b ∈ D.Oplus j) :
    AnalyticAt ℂ (Ξy D i j) (z, D.s0) :=
  D.analytic_comp (D.hOplus j) (D.hY j) i hz1 hzW

theorem mfderiv_eq_fderiv_shift_Ξx {i : Fin D.m} {j : Fin D.δ} {z : ℂ}
    (hz1 : z ∈ ball (0 : ℂ) 1) (hzW : D.ψ i z b ∈ D.Oplus j) (v : BaseModel g n) :
    fderiv ℂ (fun s : BaseModel g n => Ξx D i j (z, D.s0 + s)) 0 v =
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ i z s)) b v) := by
  rw [fderiv_shift_Φ D (analytic_Ξx D hz1 hzW).differentiableAt v]
  refine (D.mf_slice (analytic_Ξx D hz1 hzW).differentiableAt ?_ v).symm
  filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
    with s hs
  show D.X j (D.ψ i z s) =
    D.X j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
  rw [(chartAt (BaseModel g n) b).left_inv hs]

theorem mfderiv_eq_fderiv_shift_Ξy {i : Fin D.m} {j : Fin D.δ} {z : ℂ}
    (hz1 : z ∈ ball (0 : ℂ) 1) (hzW : D.ψ i z b ∈ D.Oplus j) (v : BaseModel g n) :
    fderiv ℂ (fun s : BaseModel g n => Ξy D i j (z, D.s0 + s)) 0 v =
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ i z s)) b v) := by
  rw [fderiv_shift_Φ D (analytic_Ξy D hz1 hzW).differentiableAt v]
  refine (D.mf_slice (analytic_Ξy D hz1 hzW).differentiableAt ?_ v).symm
  filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
    with s hs
  show D.Y j (D.ψ i z s) =
    D.Y j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
  rw [(chartAt (BaseModel g n) b).left_inv hs]

/-- The derivative of a base function in centred coordinates. -/
theorem fderiv_centred (h : F.B → ℂ)
    (hh : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h b) (v : BaseModel g n) :
    fderiv ℂ (fun s : BaseModel g n => h ((chartAt (BaseModel g n) b).symm (D.s0 + s))) 0 v =
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h b v) := by
  have hsymm : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n)
      (chartAt (BaseModel g n) b).symm D.s0 := by
    have h := hasMFDerivAt_chart_symm_self (E := BaseModel g n) b
    exact h.mdifferentiableAt
  have hsymm_val : (chartAt (BaseModel g n) b).symm D.s0 = b :=
    (chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)
  have hh' : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h
      ((chartAt (BaseModel g n) b).symm D.s0) := by rw [hsymm_val]; exact hh
  have hf : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
      (fun s : BaseModel g n => h ((chartAt (BaseModel g n) b).symm s)) D.s0 :=
    MDifferentiableAt.comp D.s0 hh' hsymm
  have hfd : fderiv ℂ (fun s : BaseModel g n => h ((chartAt (BaseModel g n) b).symm s)) D.s0 =
      (show BaseModel g n →L[ℂ] ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h b) := by
    rw [← mfderiv_eq_fderiv]
    have hcomp := mfderiv_comp D.s0 hh' hsymm
    rw [hsymm_val] at hcomp
    change mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
      (h ∘ ⇑(chartAt (BaseModel g n) b).symm) D.s0 = _
    rw [hcomp]
    have hid : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n)
        (chartAt (BaseModel g n) b).symm D.s0 = ContinuousLinearMap.id ℂ (BaseModel g n) := by
      have h := hasMFDerivAt_chart_symm_self (E := BaseModel g n) b
      exact h.mfderiv
    rw [hid]
    ext w
    rfl
  have h2' : HasFDerivAt (fun s : BaseModel g n => D.s0 + s)
      (ContinuousLinearMap.id ℂ (BaseModel g n)) 0 := by
    simpa using (hasFDerivAt_id (𝕜 := ℂ) (0 : BaseModel g n)).const_add D.s0
  have hf0 : HasFDerivAt (fun s : BaseModel g n => h ((chartAt (BaseModel g n) b).symm s))
      (show BaseModel g n →L[ℂ] ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h b) D.s0 := by
    have h' := hf.differentiableAt.hasFDerivAt
    rwa [hfd] at h'
  have hf0' : HasFDerivAt (fun s : BaseModel g n => h ((chartAt (BaseModel g n) b).symm s))
      (show BaseModel g n →L[ℂ] ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) h b)
      ((fun s : BaseModel g n => D.s0 + s) 0) := by
    simpa using hf0
  have hc := hf0'.comp 0 h2'
  change fderiv ℂ ((fun t : BaseModel g n => h ((chartAt (BaseModel g n) b).symm t)) ∘
    fun s : BaseModel g n => D.s0 + s) 0 v = _
  rw [hc.fderiv]
  simp
  rfl

theorem analyticAt_τ_component (j : Fin D.δ) :
    AnalyticAt ℂ (fun s : BaseModel g n => D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))) 0 := by
  have hch : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b).target :=
    contMDiffOn_chartAt_symm (F := F) (b := b)
  have hTo : IsOpen ((chartAt (BaseModel g n) b).target ∩
      (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn) :=
    hch.continuousOn.isOpen_inter_preimage (chartAt (BaseModel g n) b).open_target D.hVn
  have hcomp : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω
      (fun s => D.τ j ((chartAt (BaseModel g n) b).symm s))
      ((chartAt (BaseModel g n) b).target ∩ (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn) :=
    (D.hτ j).comp (hch.mono inter_subset_left) fun s hs => hs.2
  have hcd : ContDiffOn ℂ ω (fun s : BaseModel g n => D.τ j ((chartAt (BaseModel g n) b).symm s))
      ((chartAt (BaseModel g n) b).target ∩ (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn) :=
    contMDiffOn_iff_contDiffOn.1 hcomp
  have hlin : ContDiff ℂ ω (fun s : BaseModel g n => D.s0 + s) :=
    contDiff_const.add contDiff_id
  have hshift : ContDiffOn ℂ ω
      (fun s : BaseModel g n => D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s)))
      ((fun s : BaseModel g n => D.s0 + s) ⁻¹' ((chartAt (BaseModel g n) b).target ∩
        (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn)) :=
    hcd.comp hlin.contDiffOn fun s hs => hs
  have hopen : IsOpen ((fun s : BaseModel g n => D.s0 + s) ⁻¹'
      ((chartAt (BaseModel g n) b).target ∩ (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn)) :=
    hTo.preimage (continuous_const.add continuous_id)
  have h0 : (0 : BaseModel g n) ∈ (fun s : BaseModel g n => D.s0 + s) ⁻¹'
      ((chartAt (BaseModel g n) b).target ∩ (chartAt (BaseModel g n) b).symm ⁻¹' D.Vn) := by
    simp only [mem_preimage, add_zero]
    refine ⟨?_, ?_⟩
    · exact (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)
    · show (chartAt (BaseModel g n) b).symm D.s0 ∈ D.Vn
      rw [show D.s0 = chartAt (BaseModel g n) b b from rfl]
      rw [(chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)]
      exact D.hbVn
  exact (hshift.contDiffAt (hopen.mem_nhds h0)).analyticAt

theorem psi_injOn (i : Fin D.m) :
    Set.InjOn (fun z => D.ψ i z b) (ball (0 : ℂ) 1) := by
  intro u hu v hv h
  change D.ψ i u b = D.ψ i v b at h
  rw [← (D.psi_mem i hu).2.2, ← (D.psi_mem i hv).2.2, h]

end FSide

/-! ## Matching the two chart systems at the central fibre -/

section MatchCharts

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
  {Q : CurveFamilyData g n} {c : Q.B}
  {e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val}
  {V' : Set Q.B} {W' : Fin D.m → Set Q.T} {φ' : Fin D.m → Q.T → ℂ}
  {ψ' : Fin D.m → ℂ → Q.B → Q.T}

theorem matched_forward
    (hV' : IsOpen V') (hcV' : c ∈ V')
    (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
        ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
      (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y))
    (hmatchψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c)
    {i j : Fin D.m} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzW : D.ψ i z b ∈ D.W j) :
    ψ' i z c ∈ W' j ∧ φ' j (ψ' i z c) = D.φ j (D.ψ i z b) := by
  have hfwd : ∀ {i j : Fin D.m} {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      D.ψ i z b = D.ψ j w b → ψ' i z c = ψ' j w c := by
    intro i j z w hz hw h
    obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
      (D.psi_mem i hz).2.1
    rw [← hmatchψ i z hz x hx, ← hmatchψ j w hw x (hx.trans h)]
  have h2 := D.chart_mem j hzW
  rw [(D.psi_mem i hz).2.1] at h2
  obtain ⟨h1, h2⟩ := h2
  have h3 : ψ' i z c = ψ' j (D.φ j (D.ψ i z b)) c := (hfwd h1 hz h2).symm
  have hinv := (hW' j).2.2.2.2.1 (D.φ j (D.ψ i z b)) h1 c hcV'
  refine ⟨?_, ?_⟩
  · rw [h3]
    exact hinv.1
  · rw [h3]
    exact hinv.2.2


/-! ## The constructed nodal datum -/

section Construction

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem eventually_coordF {V : Set F.B} (hV : IsOpen V) (hb : b ∈ V) :
    ∀ᶠ s in 𝓝 (0 : BaseModel g n),
      (chartAt (BaseModel g n) b).symm (D.s0 + s) ∈ V := by
  have h0 : D.s0 ∈ (chartAt (BaseModel g n) b).target :=
    (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)
  have hcont : ContinuousAt (chartAt (BaseModel g n) b).symm D.s0 :=
    (contMDiffOn_chartAt_symm (F := F) (b := b)).continuousOn.continuousAt
      ((chartAt (BaseModel g n) b).open_target.mem_nhds h0)
  have hsum : Continuous (fun s : BaseModel g n => D.s0 + s) :=
    continuous_const.add continuous_id
  have hcont' : ContinuousAt (chartAt (BaseModel g n) b).symm
      ((fun s : BaseModel g n => D.s0 + s) 0) := by simpa using hcont
  have hc : ContinuousAt (fun s : BaseModel g n =>
      (chartAt (BaseModel g n) b).symm (D.s0 + s)) 0 :=
    hcont'.comp hsum.continuousAt
  refine hc.preimage_mem_nhds (hV.mem_nhds ?_)
  show (chartAt (BaseModel g n) b).symm (D.s0 + 0) ∈ V
  rw [add_zero]
  show (chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b b) ∈ V
  rw [(chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)]
  exact hb

theorem continuousAt_Ψ {i : Fin D.m} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt (fun p : ℂ × BaseModel g n =>
      D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2))) (z, 0) := by
  let T : ℂ × BaseModel g n → ℂ × F.B := fun p =>
    (p.1, (chartAt (BaseModel g n) b).symm (D.s0 + p.2))
  have h1 : ContinuousAt (fun p : ℂ × BaseModel g n =>
      (chartAt (BaseModel g n) b).symm (D.s0 + p.2)) (z, 0) := by
    have hsum : Continuous (fun s : BaseModel g n => D.s0 + s) :=
      continuous_const.add continuous_id
    have hcomp1 : ContinuousAt (fun p : ℂ × BaseModel g n => D.s0 + p.2) (z, 0) :=
      hsum.continuousAt.comp continuousAt_snd
    have hcont : ContinuousAt (chartAt (BaseModel g n) b).symm D.s0 :=
      (contMDiffOn_chartAt_symm (F := F) (b := b)).continuousOn.continuousAt
        ((chartAt (BaseModel g n) b).open_target.mem_nhds
          ((chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)))
    have hcont2 : ContinuousAt (chartAt (BaseModel g n) b).symm
        ((fun p : ℂ × BaseModel g n => D.s0 + p.2) (z, 0)) := by
      simpa using hcont
    exact ContinuousAt.comp (f := fun p : ℂ × BaseModel g n => D.s0 + p.2) (x := (z, 0)) hcont2 hcomp1
  have hT : ContinuousAt T (z, 0) := continuousAt_fst.prod h1
  have hpt : T (z, 0) ∈ ball (0 : ℂ) 1 ×ˢ D.V := by
    refine ⟨hz, ?_⟩
    show (chartAt (BaseModel g n) b).symm (D.s0 + 0) ∈ D.V
    rw [add_zero]
    show (chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b b) ∈ D.V
    rw [(chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)]
    exact D.hbV
  have hcat : ContinuousAt (fun q : ℂ × F.B => D.ψ i q.1 q.2) (T (z, 0)) :=
    (D.hW i).2.2.2.1.continuousOn.continuousAt ((isOpen_ball.prod D.hV).mem_nhds hpt)
  have hcomp := hcat.comp hT
  simpa [T, Function.comp] using hcomp

theorem psi_section_mem {i : Fin D.m} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    D.ψ i z b ∈ D.W i :=
  (D.psi_mem i hz).1

end Construction

theorem chart_symm_s0 {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b) :
    (chartAt (BaseModel g n) b).symm D.s0 = b :=
  (chartAt (BaseModel g n) b).left_inv (mem_chart_source _ b)

theorem analyticAt_τ'_component {g n : ℕ} (Q : CurveFamilyData g n) (c : Q.B)
    {Vn' : Set Q.B} (hVn' : IsOpen Vn') (hc : c ∈ Vn')
    {δ : ℕ} {τ' : Fin δ → Q.B → ℂ}
    (hτ' : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') (j : Fin δ) :
    AnalyticAt ℂ (fun s : BaseModel g n => τ' j (coord Q c s)) 0 := by
  have hch : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (coord Q c)
      ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) :=
    contMDiffOn_coordQ Q c
  have hcomp : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω
      (fun s => τ' j (coord Q c s))
      ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        ((extChartAt 𝓘(ℂ, BaseModel g n) c).target ∩ (extChartAt 𝓘(ℂ, BaseModel g n) c).symm ⁻¹' Vn')) := by
    have h2 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (coord Q c)
        ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
          ((extChartAt 𝓘(ℂ, BaseModel g n) c).target ∩
            (extChartAt 𝓘(ℂ, BaseModel g n) c).symm ⁻¹' Vn')) :=
      hch.mono (by intro s hs; exact hs.1)
    exact (hτ' j).comp h2 (by intro s hs; exact hs.2)
  have hTo : IsOpen (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' Vn') :=
    (contMDiffOn_coordQ Q c).continuousOn.isOpen_inter_preimage
      ((isOpen_extChartAt_target c).preimage (continuous_id.add continuous_const)) hVn'
  have hsame : ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
      ((extChartAt 𝓘(ℂ, BaseModel g n) c).target ∩
        (extChartAt 𝓘(ℂ, BaseModel g n) c).symm ⁻¹' Vn')) =
      ((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' Vn' := by
    ext s; simp [coord]
  have hcd : ContDiffOn ℂ ω (fun s : BaseModel g n => τ' j (coord Q c s))
      (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' Vn') := by
    rw [← hsame]
    exact contMDiffOn_iff_contDiffOn.1 hcomp
  have h0 : (0 : BaseModel g n) ∈
      (((fun s => s + extChartAt 𝓘(ℂ, BaseModel g n) c c) ⁻¹'
        (extChartAt 𝓘(ℂ, BaseModel g n) c).target) ∩ (coord Q c) ⁻¹' Vn') := by
    refine ⟨zero_mem_coordQ Q c, ?_⟩
    change coord Q c 0 ∈ Vn'
    rw [coord_zero]
    exact hc
  exact (hcd.contDiffAt (hTo.mem_nhds h0)).analyticAt
theorem nodal_datum :   ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ (D : WorkingCover F b),
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (Vn' : Set Q.B) (Oplus' O' : Fin D.δ → Set Q.T) (X' Y' : Fin D.δ → Q.T → ℂ)
      (τ' : Fin D.δ → Q.B → ℂ),
      (hVn' : IsOpen Vn') →
      (hcVn' : c ∈ Vn') →
      (hOplus' : ∀ j, IsOpen (Oplus' j)) →
      (hO' : ∀ j, IsOpen (O' j)) →
      (hO_eq' : ∀ j, O' j = {z | z ∈ Oplus' j ∧ ‖X' j z‖ < D.δr ∧ ‖Y' j z‖ < D.δr}) →
      (hpO' : ∀ j, (Q.realise c (e.hom (D.q j))).val ∈ O' j) →
      (hX' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (Oplus' j)) →
      (hY' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (Oplus' j)) →
      (hτ' : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') →
      (hX0' : ∀ j, X' j (Q.realise c (e.hom (D.q j))).val = 0) →
      (hY0' : ∀ j, Y' j (Q.realise c (e.hom (D.q j))).val = 0) →
      (hτc : ∀ j, τ' j c = 0) →
      (hproj' : ∀ j, ∀ z ∈ Oplus' j, Q.F.proj z ∈ Vn') →
      (hbound' : ∀ j, ∀ z ∈ Oplus' j, ‖X' j z‖ < D.δrPlus ∧ ‖Y' j z‖ < D.δrPlus) →
      (hprod' : ∀ j, ∀ z ∈ Oplus' j, X' j z * Y' j z = τ' j (Q.F.proj z)) →
      (hinj' : ∀ j, ∀ z ∈ Oplus' j, ∀ z' ∈ Oplus' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') →
      (hns' : ∀ j, ∀ z ∈ Oplus' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) →
      (hsurj' : ∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < D.δrPlus → ‖y‖ < D.δrPlus → x * y = τ' j a →
        ∃ z ∈ Oplus' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) →
      (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ Oplus' j)) →
      (hmatchX : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
        D.X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        D.Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) →
      (hdisj' : ∀ j j', j ≠ j' → Disjoint (Oplus' j) (Oplus' j')) →
      (hmark_node' : ∀ j k, Q.F.mark k c ∉ Oplus' j) →
      
    ∀ (V' : Set Q.B) (W' : Fin D.m → Set Q.T) (φ' : Fin D.m → Q.T → ℂ)
      (ψ' : Fin D.m → ℂ → Q.B → Q.T),
      (hV' : IsOpen V') →
      (hcV' : c ∈ V') →
      (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
          ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
        (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
      (hcover' : ∀ y : Q.T, Q.F.proj y = c →
        (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ' i z c = y) ∨
          ∃ j, y ∈ O' j ∧ ‖X' j y‖ < D.δr / 2 ∧ ‖Y' j y‖ < D.δr / 2) →
      (hmatchψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
      (hmarks : ∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
        ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
      (hlin : ∀ r : ℝ, 3/4 ≤ r → r < 1 →
        let Ov : Fin D.m → Fin D.m → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, D.ψ j z' b = D.ψ i z b}
        let G : Fin D.m → Fin D.m → ℂ → ℂ := fun i j z => D.φ j (D.ψ i z b)
        let KS : Fin D.m → Fin D.m → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.φ j (D.ψ i z s)) b v) /
            deriv (G i j) z
        let δw : (Fin D.m → ℂ → ℂ) → Fin D.m → Fin D.m → ℂ → ℂ := fun w i j z =>
          w j (G i j z) / deriv (G i j) z - w i z
        let VF : (Fin D.m → ℂ → ℂ) → Prop := fun w =>
          (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
          (∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → w i 0 = 0)
        let dτ : BaseModel g n → Fin D.δ → ℂ := fun v j =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b v)
        let Xb : Fin D.m → Fin D.δ → ℂ → ℂ := fun i j z => D.X j (D.ψ i z b)
        let Yb : Fin D.m → Fin D.δ → ℂ → ℂ := fun i j z => D.Y j (D.ψ i z b)
        let Ax : Fin D.m → Fin D.δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.X j (D.ψ i z b) ≠ 0}
        let Ay : Fin D.m → Fin D.δ → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.Y j (D.ψ i z b) ≠ 0}
        let KSx : Fin D.m → Fin D.δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ i z s)) b v) /
            deriv (Xb i j) z
        let KSy : Fin D.m → Fin D.δ → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ i z s)) b v) /
            deriv (Yb i j) z
        let δx : (Fin D.m → ℂ → ℂ) → (Fin D.δ → ℂ → ℂ) → Fin D.m → Fin D.δ → ℂ → ℂ := fun w u i j z =>
          u j (Xb i j z) / deriv (Xb i j) z - w i z
        let δy : (Fin D.m → ℂ → ℂ) → (Fin D.δ → ℂ → ℂ) → Fin D.m → Fin D.δ → ℂ → ℂ := fun w u i j z =>
          u j (Yb i j z) / deriv (Yb i j) z - w i z
        let VFB : (Fin D.δ → ℂ → ℂ) → Prop := fun u =>
          ∀ j, DifferentiableOn ℂ (u j) (Metric.ball (0 : ℂ) D.δr) ∧ u j 0 = 0
        ∃ C : ℝ, 0 < C ∧
          (∀ (M : ℝ) (θ : Fin D.m → Fin D.m → ℂ → ℂ) (θx θy : Fin D.m → Fin D.δ → ℂ → ℂ)
              (s : Fin D.δ → ℂ),
            (∀ i j, DifferentiableOn ℂ (θ i j) (Ov i j)) →
            (∀ i j, ∀ z ∈ Ov i j, ‖θ i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ov i k →
              θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
            (∀ i j, DifferentiableOn ℂ (θx i j) (Ax i j) ∧ DifferentiableOn ℂ (θy i j) (Ay i j)) →
            (∀ i j, ∀ z ∈ Ax i j, ‖θx i j z‖ ≤ M) →
            (∀ i j, ∀ z ∈ Ay i j, ‖θy i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ax i k →
              θ i j z = θx i k z - θx j k (G i j z) / deriv (G i j) z) →
            (∀ i j k, ∀ z ∈ Ov i j, z ∈ Ay i k →
              θ i j z = θy i k z - θy j k (G i j z) / deriv (G i j) z) →
            (∀ j, ‖s j‖ ≤ M) →
            ∃ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ) (u uy : Fin D.δ → ℂ → ℂ),
              VF w ∧ VFB u ∧ VFB uy ∧ ‖v‖ ≤ C * M ∧
              (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖u j ζ‖ ≤ C * M ∧ ‖uy j ζ‖ ≤ C * M) ∧
              (∀ i j, ∀ z ∈ Ov i j, θ i j z = KS i j v z + δw w i j z) ∧
              (∀ i j, ∀ z ∈ Ax i j, θx i j z = KSx i j v z + δx w u i j z) ∧
              (∀ i j, ∀ z ∈ Ay i j, θy i j z = KSy i j v z + δy w uy i j z) ∧
              (∀ j, dτ v j = s j)) ∧
          (∀ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ) (u uy : Fin D.δ → ℂ → ℂ),
            VF w → VFB u → VFB uy →
            (∀ i j, ∀ z ∈ Ov i j, KS i j v z + δw w i j z = 0) →
            (∀ i j, ∀ z ∈ Ax i j, KSx i j v z + δx w u i j z = 0) →
            (∀ i j, ∀ z ∈ Ay i j, KSy i j v z + δy w uy i j z = 0) →
            (∀ j, dτ v j = 0) →
            v = 0 ∧ (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0) ∧
              (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, u j ζ = 0 ∧ uy j ζ = 0))) →
    ∃ ND : NodalDatum (BaseModel g n) D.m D.δ,
      ND.LinearSolvable ∧
      (∀ i j, ND.Ω i j = ball 0 1 ∩ (fun z => D.ψ i z b) ⁻¹' D.W j) ∧
      (∀ i, ND.marked i ↔ ∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
      ND.δr = D.δr ∧
      (∀ i j, ND.Nm i j = {z | z ∈ ball 0 1 ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 ∧ ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2}) ∧
      (∀ i j, ND.Nc i j = {z | z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ) ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2 ∧ ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2}) ∧
      (∀ i j z s, ND.g i j z s = D.Φ i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.g' i j z s = φ' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ i j z s, ND.x i j z s = Ξx D i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.y i j z s = Ξy D i j (z, D.s0 + s)) ∧
      (∀ i j z s, ND.x' i j z s = X' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ i j z s, ND.y' i j z s = Y' j (Ψ' Q c ψ' i (z, s))) ∧
      (∀ j s, ND.τ j s = D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))) ∧
      (∀ j s, ND.τ' j s = τ' j (coord Q c s)) := by
  intro g n hg F b D Q c e Vn' Oplus' O' X' Y' τ' hVn' hcVn' hOplus' hO' hO_eq' hpO'
    hX' hY' hτ' hX0' hY0' hτc hproj' hbound' hprod' hinj' hns' hsurj' hmatch hmatchX
    hdisj' hmark_node' V' W' φ' ψ' hV' hcV' hW' hcover' hmatchψ hmarks hlin
  classical
  haveI : T2Space F.T := F.geom.total_hausdorff
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  have hψj_eq : ∀ {i j : Fin D.m} {z : ℂ}, z ∈ ball (0 : ℂ) 1 → D.ψ i z b ∈ D.W j →
      D.ψ j (D.G i j z) b = D.ψ i z b := by
    intro i j z hz1 hzW
    have h := (D.chart_mem j hzW).2
    rw [(D.psi_mem i hz1).2.1] at h
    exact h
  have hxval : ∀ (i : Fin D.m) (j : Fin D.δ) (z : ℂ),
      Ξx D i j (z, D.s0 + 0) = D.X j (D.ψ i z b) := by
    intro i j z
    rw [add_zero]
    show D.X j (D.Ψ i (z, D.s0)) = _
    rw [D.Ψ_s0]
  have hyval : ∀ (i : Fin D.m) (j : Fin D.δ) (z : ℂ),
      Ξy D i j (z, D.s0 + 0) = D.Y j (D.ψ i z b) := by
    intro i j z
    rw [add_zero]
    show D.Y j (D.Ψ i (z, D.s0)) = _
    rw [D.Ψ_s0]
  let ND : NodalDatum (BaseModel g n) D.m D.δ :=
    { Ω := fun i j => ball (0 : ℂ) 1 ∩ (fun z => D.ψ i z b) ⁻¹' D.W j
      g := fun i j z s => D.Φ i j (z, D.s0 + s)
      g' := fun i j z s => φ' j (Ψ' Q c ψ' i (z, s))
      marked := fun i => ∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t
      δr := D.δr
      Nm := fun i j => {z | z ∈ ball (0 : ℂ) 1 ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 ∧
        ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2}
      Nc := fun i j => {z | z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ) ∧ D.ψ i z b ∈ D.Oplus j ∧
        ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2 ∧
        ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2}
      x := fun i j z s => Ξx D i j (z, D.s0 + s)
      y := fun i j z s => Ξy D i j (z, D.s0 + s)
      x' := fun i j z s => X' j (Ψ' Q c ψ' i (z, s))
      y' := fun i j z s => Y' j (Ψ' Q c ψ' i (z, s))
      τ := fun j s => D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))
      τ' := fun j s => τ' j (coord Q c s)
      isOpen := fun i j => (D.psi_cont i).isOpen_inter_preimage isOpen_ball (D.hW j).1
      subset := fun i j => inter_subset_left
      diag := fun i => inter_eq_left.2 fun z hz => (D.psi_mem i hz).1
      analytic := fun i j z hz => analyticAt_shift (analytic_Φ D hz.1 hz.2)
      analytic' := fun i j z hz =>
        analyticAt_compQ (Q := Q) (c := c) (i := i) hV' hcV' (hW' i).2.2.2.1 (hW' j).1
          (hW' j).2.2.1 hz.1 (matched_forward (D := D) hV' hcV' hW' hmatchψ hz.1 hz.2).1
      self := fun i z hz => by
        have e1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
          continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
        have e2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            (chartAt (BaseModel g n) b).symm (D.s0 + p.2) ∈ D.V :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            (eventually_coordF D D.hV D.hbV)
        have e3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            (eventually_coordQ_mem hV' hcV')
        filter_upwards [e1, e2, e3] with p h1 h2 h3
        exact ⟨((D.hW i).2.2.2.2.1 p.1 h1 _ h2).2.2, ((hW' i).2.2.2.2.1 p.1 h1 _ h3).2.2⟩
      central := fun i j z hz => by
        have hQW := matched_forward (D := D) hV' hcV' hW' hmatchψ hz.1 hz.2
        have hψj := hψj_eq hz.1 hz.2
        refine ⟨?_, ?_, ?_⟩
        · show φ' j (Ψ' Q c ψ' i (z, 0)) = D.Φ i j (z, D.s0 + 0)
          show φ' j (ψ' i z (coord Q c 0)) = D.Φ i j (z, D.s0 + 0)
          rw [coord_zero, hQW.2, add_zero]
          exact (D.Φ_s0 i j z).symm
        · refine ⟨?_, ?_⟩
          · show D.Φ i j (z, D.s0 + 0) ∈ ball (0 : ℂ) 1
            rw [add_zero, D.Φ_s0]
            exact (D.chart_mem j hz.2).1
          · show D.ψ j (D.Φ i j (z, D.s0 + 0)) b ∈ D.W i
            rw [add_zero, D.Φ_s0, hψj]
            exact (D.psi_mem i hz.1).1
        · show D.Φ j i (D.Φ i j (z, D.s0 + 0), D.s0 + 0) = z
          rw [add_zero]
          show D.φ i (D.Ψ j (D.Φ i j (z, D.s0), D.s0)) = z
          rw [show D.Φ i j (z, D.s0) = D.G i j z from D.Φ_s0 i j z]
          rw [D.Ψ_s0]
          rw [hψj, (D.psi_mem i hz.1).2.2]
      cocycle := fun i j k z hz hjk => by
        have hψj := hψj_eq hz.1 hz.2
        have hik : D.ψ i z b ∈ D.W k := by
          have h := hjk.2
          change D.ψ j (D.Φ i j (z, D.s0 + 0)) b ∈ D.W k at h
          rwa [add_zero, D.Φ_s0, hψj] at h
        refine ⟨⟨hz.1, hik⟩, ?_⟩
        have e1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
          continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz.1)
        have e2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            (chartAt (BaseModel g n) b).symm (D.s0 + p.2) ∈ D.V :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            (eventually_coordF D D.hV D.hbV)
        have e3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
          (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
            (eventually_coordQ_mem hV' hcV')
        have e4 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)) ∈ D.W j := by
          refine (continuousAt_Ψ D hz.1).preimage_mem_nhds ((D.hW j).1.mem_nhds ?_)
          show D.ψ i z ((chartAt (BaseModel g n) b).symm (D.s0 + 0)) ∈ D.W j
          rw [add_zero, chart_symm_s0 D]
          exact hz.2
        have e5 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            ψ' i p.1 (coord Q c p.2) ∈ W' j := by
          refine (continuousAt_Ψ' (Q := Q) (c := c) (i := i) hV' hcV'
            (hW' i).2.2.2.1 hz.1).preimage_mem_nhds ((hW' j).1.mem_nhds ?_)
          show ψ' i z (coord Q c 0) ∈ W' j
          rw [coord_zero]
          exact (matched_forward (D := D) hV' hcV' hW' hmatchψ hz.1 hz.2).1
        filter_upwards [e1, e2, e3, e4, e5] with p h1 h2 h3 h4 h5
        constructor
        · show D.Φ i k (p.1, D.s0 + p.2) =
              D.Φ j k (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2)
          show D.φ k (D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2))) =
            D.φ k (D.ψ j (D.φ j (D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2))))
              ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)))
          have hproj : F.F.proj (D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2))) =
              (chartAt (BaseModel g n) b).symm (D.s0 + p.2) :=
            ((D.hW i).2.2.2.2.1 p.1 h1 _ h2).2.1
          have hinv := (D.chart_mem j h4).2
          rw [hproj] at hinv
          rw [hinv]
        · show φ' k (Ψ' Q c ψ' i (p.1, p.2)) =
              φ' k (Ψ' Q c ψ' j (φ' j (Ψ' Q c ψ' i (p.1, p.2)), p.2))
          show φ' k (ψ' i p.1 (coord Q c p.2)) =
            φ' k (ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2))
          have hproj' : Q.F.proj (ψ' i p.1 (coord Q c p.2)) = coord Q c p.2 :=
            ((hW' i).2.2.2.2.1 p.1 h1 _ h3).2.1
          have hinv' := ((hW' j).2.2.2.2.2 _ h5).2
          rw [hproj'] at hinv'
          rw [hinv']
      cover := fun i z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
        rcases D.hcov (D.ψ i z b) (D.psi_mem i hz1).2.1 with ⟨j, w, hw, h⟩ | ⟨j, hO, hX, hY⟩
        · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hw
          refine Or.inl ⟨j, ⟨hz1, ?_⟩, ?_⟩
          · change D.ψ i z b ∈ D.W j
            rw [← h]
            exact (D.psi_mem j hw1).1
          · show D.Φ i j (z, D.s0 + 0) ∈ ball (0 : ℂ) (1 / 2)
            rw [add_zero, D.Φ_s0]
            show D.φ j (D.ψ i z b) ∈ ball (0 : ℂ) (1 / 2)
            rw [← h, (D.psi_mem j hw1).2.2]
            exact hw
        · refine Or.inr ⟨j, ?_, ?_, ?_⟩
          · refine ⟨hz1, D.O_subset j hO, ?_, ?_⟩
            · exact lt_of_lt_of_le hX (by linarith [D.hδr, D.hδr_lt])
            · exact lt_of_lt_of_le hY (by linarith [D.hδr, D.hδr_lt])
          · show ‖Ξx D i j (z, D.s0 + 0)‖ < D.δr / 2
            rw [hxval]
            exact hX
          · show ‖Ξy D i j (z, D.s0 + 0)‖ < D.δr / 2
            rw [hyval]
            exact hY
      compact := fun i j r hr => by
        change IsCompact {z | z ∈ closedBall (0 : ℂ) r ∧
          z ∈ ball (0 : ℂ) 1 ∩ (fun z => D.ψ i z b) ⁻¹' D.W j ∧
          D.Φ i j (z, D.s0 + 0) ∈ closedBall (0 : ℂ) r}
        have heq : {z | z ∈ closedBall (0 : ℂ) r ∧
              z ∈ ball (0 : ℂ) 1 ∩ (fun z => D.ψ i z b) ⁻¹' D.W j ∧
              D.Φ i j (z, D.s0 + 0) ∈ closedBall (0 : ℂ) r} =
            Prod.fst '' ((closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) ∩
              (fun x : ℂ × ℂ => (D.ψ i x.1 b, D.ψ j x.2 b)) ⁻¹' diagonal F.T) := by
          ext z
          constructor
          · rintro ⟨hz, hΩ, hg⟩
            rw [add_zero, D.Φ_s0] at hg
            refine ⟨(z, D.G i j z), ⟨⟨hz, hg⟩, ?_⟩, rfl⟩
            have h := (D.chart_mem j hΩ.2).2
            rw [(D.psi_mem i hΩ.1).2.1] at h
            exact h.symm
          · rintro ⟨⟨a, w⟩, ⟨⟨ha, hw⟩, hEq⟩, rfl⟩
            have ha1 : a ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr ha
            have hw1 : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hw
            change D.ψ i a b = D.ψ j w b at hEq
            have hmem : D.ψ i a b ∈ D.W j := by
              rw [hEq]
              exact (D.psi_mem j hw1).1
            refine ⟨ha, ⟨ha1, hmem⟩, ?_⟩
            rw [add_zero, D.Φ_s0]
            show D.φ j (D.ψ i a b) ∈ closedBall (0 : ℂ) r
            rw [hEq, (D.psi_mem j hw1).2.2]
            exact hw
        rw [heq]
        have hK : IsCompact (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          (isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) r)
        have hca : ContinuousOn (fun x : ℂ × ℂ => D.ψ i x.1 b)
            (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          (D.psi_cont i).comp continuous_fst.continuousOn fun _ hx =>
            closedBall_subset_ball hr hx.1
        have hcb : ContinuousOn (fun x : ℂ × ℂ => D.ψ j x.2 b)
            (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          (D.psi_cont j).comp continuous_snd.continuousOn fun _ hx =>
            closedBall_subset_ball hr hx.2
        have hc : ContinuousOn (fun x : ℂ × ℂ => (D.ψ i x.1 b, D.ψ j x.2 b))
            (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
          ContinuousOn.prod hca hcb
        exact (hK.of_isClosed_subset
          (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_diagonal)
          inter_subset_left).image continuous_fst
      marked_notMem := fun i j hi hji h0 => by
        obtain ⟨k, hk⟩ := hi
        obtain ⟨i0, hi0, -, hother⟩ := hmarks k
        have h01 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have hii : i = i0 := by
          by_contra hne
          exact (hother i hne).1 b D.hbV (by
            rw [← hk b D.hbV]
            exact (D.psi_mem i h01).1)
        subst hii
        have h2 : D.ψ i 0 b ∈ D.W j := h0.2
        rw [hk b D.hbV] at h2
        exact (hother j hji).1 b D.hbV h2
      hδr := D.hδr
      isOpen_Nm := fun i j => by
        have ha : IsOpen (D.Oplus j ∩ D.X j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2)) :=
          (D.hX j).continuousOn.isOpen_inter_preimage (D.hOplus j) isOpen_ball
        have hb : IsOpen (D.Oplus j ∩ D.Y j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2)) :=
          (D.hY j).continuousOn.isOpen_inter_preimage (D.hOplus j) isOpen_ball
        have h1' : IsOpen ((D.Oplus j ∩ D.X j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2)) ∩
            (D.Oplus j ∩ D.Y j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2))) := ha.inter hb
        have h1 : IsOpen (D.Oplus j ∩ D.X j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2) ∩
            D.Y j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2)) := by
          convert h1' using 1
          ext z
          simp only [mem_inter_iff]
          tauto
        have hset : {z | z ∈ ball (0 : ℂ) 1 ∧ D.ψ i z b ∈ D.Oplus j ∧
              ‖D.X j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2 ∧
              ‖D.Y j (D.ψ i z b)‖ < (D.δr + D.δrPlus) / 2} =
            ball (0 : ℂ) 1 ∩ (fun z => D.ψ i z b) ⁻¹'
              (D.Oplus j ∩ D.X j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2) ∩
                D.Y j ⁻¹' ball (0 : ℂ) ((D.δr + D.δrPlus) / 2)) := by
          ext z
          simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
          tauto
        have hgoal := (D.psi_cont i).isOpen_inter_preimage isOpen_ball h1
        convert hgoal using 1
      Nm_subset := fun i j z hz => hz.1
      Nm_sub_Nc := fun i j z hz h15 =>
        ⟨mem_closedBall.2 (le_of_lt (by simpa using h15)), hz.2.1, le_of_lt hz.2.2.1,
          le_of_lt hz.2.2.2⟩
      compact_Nc := fun i j => by
        change IsCompact {z | z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ) ∧ D.ψ i z b ∈ D.Oplus j ∧
          ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2 ∧
          ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2}
        let c0 : ℝ := (D.δr + D.δrPlus) / 2
        have hc0lt : c0 < D.δrPlus := by
          show (D.δr + D.δrPlus) / 2 < D.δrPlus
          linarith [D.hδr_lt]
        set K : Set (ℂ × ℂ) := {p | p.1 ∈ closedBall (0 : ℂ) c0 ∧ p.2 ∈ closedBall (0 : ℂ) c0 ∧
          p.1 * p.2 = D.τ j b} with hKdef
        have hK : IsCompact K := by
          have hprod : IsCompact (closedBall (0 : ℂ) c0 ×ˢ closedBall (0 : ℂ) c0) :=
            (isCompact_closedBall (0 : ℂ) c0).prod (isCompact_closedBall (0 : ℂ) c0)
          have h1 : IsClosed (closedBall (0 : ℂ) c0 ×ˢ closedBall (0 : ℂ) c0) :=
            hprod.isClosed
          have h2 : IsClosed {p : ℂ × ℂ | p.1 * p.2 = D.τ j b} :=
            isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
          have hKclosed : IsClosed K := by
            have heq : K = (closedBall (0 : ℂ) c0 ×ˢ closedBall (0 : ℂ) c0) ∩
                {p : ℂ × ℂ | p.1 * p.2 = D.τ j b} := by
              ext p
              simp only [K, mem_setOf_eq, mem_inter_iff, mem_prod]
              tauto
            rw [heq]
            exact h1.inter h2
          exact hprod.of_isClosed_subset hKclosed (by
            intro p hp
            exact ⟨hp.1, hp.2.1⟩)
        have hZcont : ContinuousOn (fun p : ℂ × ℂ => D.Z j b p.1 p.2) K := by
          have hι : Continuous (fun p : ℂ × ℂ => ((b, p.1), p.2) : ℂ × ℂ → (F.B × ℂ) × ℂ) :=
            (continuous_const.prod_mk continuous_fst).prod_mk continuous_snd
          have hmaps : MapsTo (fun p : ℂ × ℂ => ((b, p.1), p.2)) K
              {p : (F.B × ℂ) × ℂ | p.1.1 ∈ D.Vn ∧ ‖p.1.2‖ < D.δrPlus ∧ ‖p.2‖ < D.δrPlus ∧
                p.1.2 * p.2 = D.τ j p.1.1} := by
            intro p hp
            refine ⟨D.hbVn, ?_, ?_, hp.2.2⟩
            · change ‖p.1‖ < D.δrPlus
              exact lt_of_le_of_lt (by simpa using mem_closedBall.1 hp.1) hc0lt
            · change ‖p.2‖ < D.δrPlus
              exact lt_of_le_of_lt (by simpa using mem_closedBall.1 hp.2.1) hc0lt
          have h := (D.hZ j).continuousOn.comp hι.continuousOn hmaps
          simpa [Function.comp] using h
        set S : Set F.T := (fun p : ℂ × ℂ => D.Z j b p.1 p.2) '' K with hS
        have hSc : IsCompact S := hK.image_of_continuousOn hZcont
        have hNc : {z | z ∈ closedBall (0 : ℂ) (15 / 16 : ℝ) ∧ D.ψ i z b ∈ D.Oplus j ∧
              ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2 ∧
              ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2} =
            closedBall (0 : ℂ) (15 / 16 : ℝ) ∩ (fun z => D.ψ i z b) ⁻¹' S := by
          ext z
          constructor
          · rintro ⟨hz, hO, hXb, hYb⟩
            have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
            have hxmem : D.X j (D.ψ i z b) ∈ ball (0 : ℂ) D.δrPlus := by
              rw [mem_ball_zero_iff]
              exact lt_of_le_of_lt (by simpa using hXb) hc0lt
            have hymem : D.Y j (D.ψ i z b) ∈ ball (0 : ℂ) D.δrPlus := by
              rw [mem_ball_zero_iff]
              exact lt_of_le_of_lt (by simpa using hYb) hc0lt
            rw [mem_ball_zero_iff] at hxmem hymem
            have hXY : D.X j (D.ψ i z b) * D.Y j (D.ψ i z b) = D.τ j b := by
              have h := D.hprod j (D.ψ i z b) hO
              rw [(D.psi_mem i hz1).2.1] at h
              exact h
            have hinv := D.hinverse j b D.hbVn (D.X j (D.ψ i z b)) (D.Y j (D.ψ i z b))
              hxmem hymem hXY
            have hZeq : D.Z j b (D.X j (D.ψ i z b)) (D.Y j (D.ψ i z b)) = D.ψ i z b :=
              D.hinj j _ hinv.1 (D.ψ i z b) hO
                (by rw [hinv.2.1, (D.psi_mem i hz1).2.1]) hinv.2.2.1 hinv.2.2.2
            refine ⟨hz, ⟨D.X j (D.ψ i z b), D.Y j (D.ψ i z b)⟩, ⟨?_, ?_, ?_⟩, hZeq⟩
            · exact mem_closedBall.2 (by simpa using hXb)
            · exact mem_closedBall.2 (by simpa using hYb)
            · exact hXY
          · rintro ⟨hz, p, hp, hpz⟩
            change D.Z j b p.1 p.2 = D.ψ i z b at hpz
            have hp1 : ‖p.1‖ < D.δrPlus :=
              lt_of_le_of_lt (by simpa using mem_closedBall.1 hp.1) hc0lt
            have hp2 : ‖p.2‖ < D.δrPlus :=
              lt_of_le_of_lt (by simpa using mem_closedBall.1 hp.2.1) hc0lt
            have hinv := D.hinverse j b D.hbVn p.1 p.2 hp1 hp2 hp.2.2
            refine ⟨hz, ?_, ?_, ?_⟩
            · show D.ψ i z b ∈ D.Oplus j
              rw [← hpz]
              exact hinv.1
            · show ‖D.X j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2
              rw [← hpz, hinv.2.2.1]
              simpa [c0] using mem_closedBall.1 hp.1
            · show ‖D.Y j (D.ψ i z b)‖ ≤ (D.δr + D.δrPlus) / 2
              rw [← hpz, hinv.2.2.2]
              simpa [c0] using mem_closedBall.1 hp.2.1
        rw [hNc]
        have hcball : IsCompact (closedBall (0 : ℂ) (15 / 16 : ℝ)) :=
          isCompact_closedBall (0 : ℂ) (15 / 16 : ℝ)
        have hcontOn : ContinuousOn (fun z => D.ψ i z b) (closedBall (0 : ℂ) (15 / 16 : ℝ)) :=
          (D.psi_cont i).mono (closedBall_subset_ball (by norm_num))
        haveI : CompactSpace ↥(closedBall (0 : ℂ) (15 / 16 : ℝ)) :=
          isCompact_iff_compactSpace.mp hcball
        have hclosed : IsClosed {z : ↥(closedBall (0 : ℂ) (15 / 16 : ℝ)) |
            D.ψ i z.1 b ∈ S} :=
          hSc.isClosed.preimage hcontOn.restrict
        have hcomp := (hclosed.isCompact).image continuous_subtype_val
        convert hcomp using 1
        ext z
        constructor
        · rintro ⟨hz, hzS⟩
          exact ⟨⟨z, hz⟩, hzS, rfl⟩
        · rintro ⟨⟨y, hy⟩, hyS, hyz⟩
          subst hyz
          exact ⟨hy, hyS⟩
      analytic_x := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz.1
        exact analyticAt_shift (D.analytic_comp (D.hOplus j) (D.hX j) i hz1 hz.2.1)
      analytic_y := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz.1
        exact analyticAt_shift (D.analytic_comp (D.hOplus j) (D.hY j) i hz1 hz.2.1)
      analytic_x' := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz.1
        have hmemO : D.ψ i z b ∈ D.Oplus j := hz.2.1
        obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
          (D.psi_mem i hz1).2.1
        have hmψ := hmatchψ i z hz1 x hx
        have hO' : ψ' i z c ∈ Oplus' j := by
          rw [← hmψ]
          exact (hmatch j x).1 (hx ▸ hmemO)
        exact analyticAt_compQ (Q := Q) (c := c) (i := i) hV' hcV' (hW' i).2.2.2.1
          (hOplus' j) (hX' j) hz1 hO'
      analytic_y' := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz.1
        have hmemO : D.ψ i z b ∈ D.Oplus j := hz.2.1
        obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
          (D.psi_mem i hz1).2.1
        have hmψ := hmatchψ i z hz1 x hx
        have hO' : ψ' i z c ∈ Oplus' j := by
          rw [← hmψ]
          exact (hmatch j x).1 (hx ▸ hmemO)
        exact analyticAt_compQ (Q := Q) (c := c) (i := i) hV' hcV' (hW' i).2.2.2.1
          (hOplus' j) (hY' j) hz1 hO'
      analytic_τ := fun j => analyticAt_τ_component D j
      analytic_τ' := fun j => analyticAt_τ'_component Q c hVn' hcVn' hτ' j
      central_x := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
          (D.psi_mem i hz1).2.1
        have hmψ := hmatchψ i z hz1 x hx
        have hXeq := (hmatchX j x (hx ▸ hz.2.1)).1
        rw [hx] at hXeq
        show X' j (Ψ' Q c ψ' i (z, 0)) = Ξx D i j (z, D.s0 + 0)
        show X' j (ψ' i z (coord Q c 0)) = Ξx D i j (z, D.s0 + 0)
        rw [coord_zero, ← hmψ, hxval]
        exact hXeq.symm
      central_y := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
          (D.psi_mem i hz1).2.1
        have hmψ := hmatchψ i z hz1 x hx
        have hYeq := (hmatchX j x (hx ▸ hz.2.1)).2
        rw [hx] at hYeq
        show Y' j (Ψ' Q c ψ' i (z, 0)) = Ξy D i j (z, D.s0 + 0)
        show Y' j (ψ' i z (coord Q c 0)) = Ξy D i j (z, D.s0 + 0)
        rw [coord_zero, ← hmψ, hyval]
        exact hYeq.symm
      tau_zero := fun j => by
        show D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + 0)) = 0
        rw [add_zero, chart_symm_s0 D]
        exact D.hτb j
      tau'_zero := fun j => by
        show τ' j (coord Q c 0) = 0
        rw [coord_zero]
        exact hτc j
      cocycle_x := fun i j k z hz hzNc => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        have hΨ := Ψ_overlap' D hz.1 hz.2
        have hsum : Continuous (fun s : BaseModel g n => D.s0 + s) :=
          continuous_const.add continuous_id
        have hTcont : ContinuousAt (fun p : ℂ × BaseModel g n => (p.1, D.s0 + p.2)) (z, 0) :=
          continuousAt_fst.prod (hsum.continuousAt.comp continuousAt_snd)
        have hT : Tendsto (fun p : ℂ × BaseModel g n => (p.1, D.s0 + p.2)) (𝓝 (z, 0))
            (𝓝 (z, D.s0)) := by
          have := hTcont.tendsto
          simpa using this
        have h1 := hT.eventually hΨ
        have h2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            ψ' i p.1 (coord Q c p.2) =
              ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2) := by
          have e1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
            continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz.1)
          have e2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
            (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
              (eventually_coordQ_mem hV' hcV')
          have e3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
              ψ' i p.1 (coord Q c p.2) ∈ W' j := by
            refine (continuousAt_Ψ' (Q := Q) (c := c) (i := i) hV' hcV'
              (hW' i).2.2.2.1 hz.1).preimage_mem_nhds ((hW' j).1.mem_nhds ?_)
            show ψ' i z (coord Q c 0) ∈ W' j
            rw [coord_zero]
            exact (matched_forward (D := D) hV' hcV' hW' hmatchψ hz.1 hz.2).1
          filter_upwards [e1, e2, e3] with p h1p h2p h3p
          have hproj' : Q.F.proj (ψ' i p.1 (coord Q c p.2)) = coord Q c p.2 :=
            ((hW' i).2.2.2.2.1 p.1 h1p _ h2p).2.1
          have hinv := ((hW' j).2.2.2.2.2 _ h3p).2
          rw [hproj'] at hinv
          exact hinv.symm
        filter_upwards [h1, h2] with p hp1 hp2
        constructor
        · show Ξx D i k (p.1, D.s0 + p.2) =
              Ξx D j k (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2)
          show D.X k (D.Ψ i (p.1, D.s0 + p.2)) =
            D.X k (D.Ψ j (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2))
          rw [show D.Ψ i (p.1, D.s0 + p.2) =
            D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)) from rfl,
            show D.Ψ j (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2) =
            D.ψ j (D.Φ i j (p.1, D.s0 + p.2))
              ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)) from rfl]
          exact congrArg (D.X k) hp1
        · show X' k (Ψ' Q c ψ' i (p.1, p.2)) =
              X' k (Ψ' Q c ψ' j (φ' j (Ψ' Q c ψ' i (p.1, p.2)), p.2))
          show X' k (ψ' i p.1 (coord Q c p.2)) =
            X' k (ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2))
          exact congrArg (X' k) hp2
      cocycle_y := fun i j k z hz hzNc => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        have hΨ := Ψ_overlap' D hz.1 hz.2
        have hsum : Continuous (fun s : BaseModel g n => D.s0 + s) :=
          continuous_const.add continuous_id
        have hTcont : ContinuousAt (fun p : ℂ × BaseModel g n => (p.1, D.s0 + p.2)) (z, 0) :=
          continuousAt_fst.prod (hsum.continuousAt.comp continuousAt_snd)
        have hT : Tendsto (fun p : ℂ × BaseModel g n => (p.1, D.s0 + p.2)) (𝓝 (z, 0))
            (𝓝 (z, D.s0)) := by
          have := hTcont.tendsto
          simpa using this
        have h1 := hT.eventually hΨ
        have h2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
            ψ' i p.1 (coord Q c p.2) =
              ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2) := by
          have e1 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), p.1 ∈ ball (0 : ℂ) 1 :=
            continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz.1)
          have e2 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0), coord Q c p.2 ∈ V' :=
            (continuous_snd.tendsto (z, (0 : BaseModel g n))).eventually
              (eventually_coordQ_mem hV' hcV')
          have e3 : ∀ᶠ p : ℂ × BaseModel g n in 𝓝 (z, 0),
              ψ' i p.1 (coord Q c p.2) ∈ W' j := by
            refine (continuousAt_Ψ' (Q := Q) (c := c) (i := i) hV' hcV'
              (hW' i).2.2.2.1 hz.1).preimage_mem_nhds ((hW' j).1.mem_nhds ?_)
            show ψ' i z (coord Q c 0) ∈ W' j
            rw [coord_zero]
            exact (matched_forward (D := D) hV' hcV' hW' hmatchψ hz.1 hz.2).1
          filter_upwards [e1, e2, e3] with p h1p h2p h3p
          have hproj' : Q.F.proj (ψ' i p.1 (coord Q c p.2)) = coord Q c p.2 :=
            ((hW' i).2.2.2.2.1 p.1 h1p _ h2p).2.1
          have hinv := ((hW' j).2.2.2.2.2 _ h3p).2
          rw [hproj'] at hinv
          exact hinv.symm
        filter_upwards [h1, h2] with p hp1 hp2
        constructor
        · show Ξy D i k (p.1, D.s0 + p.2) =
              Ξy D j k (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2)
          show D.Y k (D.Ψ i (p.1, D.s0 + p.2)) =
            D.Y k (D.Ψ j (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2))
          rw [show D.Ψ i (p.1, D.s0 + p.2) =
            D.ψ i p.1 ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)) from rfl,
            show D.Ψ j (D.Φ i j (p.1, D.s0 + p.2), D.s0 + p.2) =
            D.ψ j (D.Φ i j (p.1, D.s0 + p.2))
              ((chartAt (BaseModel g n) b).symm (D.s0 + p.2)) from rfl]
          exact congrArg (D.Y k) hp1
        · show Y' k (Ψ' Q c ψ' i (p.1, p.2)) =
              Y' k (Ψ' Q c ψ' j (φ' j (Ψ' Q c ψ' i (p.1, p.2)), p.2))
          show Y' k (ψ' i p.1 (coord Q c p.2)) =
            Y' k (ψ' j (φ' j (ψ' i p.1 (coord Q c p.2))) (coord Q c p.2))
          exact congrArg (Y' k) hp2
      prod := fun i j z hz => by
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        have hmem : D.ψ i z b ∈ D.Oplus j := hz.2.1
        have hsum : Continuous (fun s : BaseModel g n => D.s0 + s) :=
          continuous_const.add continuous_id
        have h1c : ContinuousAt (fun s : BaseModel g n =>
            D.ψ i z ((chartAt (BaseModel g n) b).symm (D.s0 + s))) 0 := by
          have hpair : Continuous (fun s : BaseModel g n => (z, s)) :=
            (continuous_const : Continuous fun _ : BaseModel g n => z).prod_mk continuous_id
          have h := (continuousAt_Ψ D (i := i) hz1).comp hpair.continuousAt
          simpa [Function.comp] using h
        have e1 : ∀ᶠ s : BaseModel g n in 𝓝 0,
            (chartAt (BaseModel g n) b).symm (D.s0 + s) ∈ D.V :=
          eventually_coordF D D.hV D.hbV
        have e2 : ∀ᶠ s : BaseModel g n in 𝓝 0, coord Q c s ∈ V' :=
          eventually_coordQ_mem hV' hcV'
        have e3 : ∀ᶠ s : BaseModel g n in 𝓝 0,
            D.ψ i z ((chartAt (BaseModel g n) b).symm (D.s0 + s)) ∈ D.Oplus j := by
          refine h1c.preimage_mem_nhds ((D.hOplus j).mem_nhds ?_)
          show D.ψ i z ((chartAt (BaseModel g n) b).symm (D.s0 + 0)) ∈ D.Oplus j
          rw [add_zero, chart_symm_s0 D]
          exact hmem
        have e4 : ∀ᶠ s : BaseModel g n in 𝓝 0, ψ' i z (coord Q c s) ∈ Oplus' j := by
          have h2c : ContinuousAt (fun s : BaseModel g n => ψ' i z (coord Q c s)) 0 := by
            have hpair : Continuous (fun s : BaseModel g n => (z, s)) :=
              (continuous_const : Continuous fun _ : BaseModel g n => z).prod_mk continuous_id
            have h := (continuousAt_Ψ' (Q := Q) (c := c) (i := i) hV' hcV'
              (hW' i).2.2.2.1 hz1).comp hpair.continuousAt
            simpa [Function.comp] using h
          refine h2c.preimage_mem_nhds ((hOplus' j).mem_nhds ?_)
          show ψ' i z (coord Q c 0) ∈ Oplus' j
          rw [coord_zero]
          obtain ⟨x, hx⟩ := exists_realise (g := g) (n := n) (F := F) (b := b) (D.ψ i z b)
            (D.psi_mem i hz1).2.1
          rw [← hmatchψ i z hz1 x hx]
          exact (hmatch j x).1 (hx ▸ hmem)
        filter_upwards [e1, e2, e3, e4] with s h1 h2 h3 h4
        constructor
        · show D.X j (D.Ψ i (z, D.s0 + s)) * D.Y j (D.Ψ i (z, D.s0 + s)) =
              D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))
          have hproj : F.F.proj (D.Ψ i (z, D.s0 + s)) =
              (chartAt (BaseModel g n) b).symm (D.s0 + s) := by
            show F.F.proj (D.ψ i z ((chartAt (BaseModel g n) b).symm (D.s0 + s))) = _
            exact ((D.hW i).2.2.2.2.1 z hz1 _ h1).2.1
          have hp := D.hprod j (D.Ψ i (z, D.s0 + s)) h3
          rw [hproj] at hp
          exact hp
        · show X' j (Ψ' Q c ψ' i (z, s)) * Y' j (Ψ' Q c ψ' i (z, s)) =
              τ' j (coord Q c s)
          show X' j (ψ' i z (coord Q c s)) * Y' j (ψ' i z (coord Q c s)) = τ' j (coord Q c s)
          have hproj : Q.F.proj (ψ' i z (coord Q c s)) = coord Q c s :=
            ((hW' i).2.2.2.2.1 z hz1 _ h2).2.1
          have hp := hprod' j (ψ' i z (coord Q c s)) h4
          rw [hproj] at hp
          exact hp
      inj_x := fun i j => by
        intro z hz z' hz' h
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1.1
        have hz'1 : z' ∈ ball (0 : ℂ) 1 := hz'.1.1
        have hzX : D.X j (D.ψ i z b) ≠ 0 := by
          intro h0
          apply hz.2
          change Ξx D i j (z, D.s0 + 0) = 0
          rw [hxval i j z]
          exact h0
        have hz'X : D.X j (D.ψ i z' b) ≠ 0 := by
          intro h0
          apply hz'.2
          change Ξx D i j (z', D.s0 + 0) = 0
          rw [hxval i j z']
          exact h0
        have hX : D.X j (D.ψ i z b) = D.X j (D.ψ i z' b) := by
          have h := h
          change Ξx D i j (z, D.s0 + 0) = Ξx D i j (z', D.s0 + 0) at h
          rw [hxval i j z, hxval i j z'] at h
          exact h
        have hY0 : D.Y j (D.ψ i z b) = 0 := by
          have h := D.hprod j (D.ψ i z b) hz.1.2.1
          rw [(D.psi_mem i hz1).2.1, D.hτb] at h
          exact (mul_eq_zero.1 h).resolve_left hzX
        have hY0' : D.Y j (D.ψ i z' b) = 0 := by
          have h := D.hprod j (D.ψ i z' b) hz'.1.2.1
          rw [(D.psi_mem i hz'1).2.1, D.hτb] at h
          exact (mul_eq_zero.1 h).resolve_left hz'X
        have hY : D.Y j (D.ψ i z b) = D.Y j (D.ψ i z' b) := by rw [hY0, hY0']
        have hinj := D.hinj j _ hz.1.2.1 _ hz'.1.2.1
          (by rw [(D.psi_mem i hz1).2.1, (D.psi_mem i hz'1).2.1]) hX hY
        exact psi_injOn D i hz1 hz'1 hinj
      inj_y := fun i j => by
        intro z hz z' hz' h
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1.1
        have hz'1 : z' ∈ ball (0 : ℂ) 1 := hz'.1.1
        have hzY : D.Y j (D.ψ i z b) ≠ 0 := by
          intro h0
          apply hz.2
          change Ξy D i j (z, D.s0 + 0) = 0
          rw [hyval i j z]
          exact h0
        have hz'Y : D.Y j (D.ψ i z' b) ≠ 0 := by
          intro h0
          apply hz'.2
          change Ξy D i j (z', D.s0 + 0) = 0
          rw [hyval i j z']
          exact h0
        have hY : D.Y j (D.ψ i z b) = D.Y j (D.ψ i z' b) := by
          have h := h
          change Ξy D i j (z, D.s0 + 0) = Ξy D i j (z', D.s0 + 0) at h
          rw [hyval i j z, hyval i j z'] at h
          exact h
        have hX0 : D.X j (D.ψ i z b) = 0 := by
          have h := D.hprod j (D.ψ i z b) hz.1.2.1
          rw [(D.psi_mem i hz1).2.1, D.hτb] at h
          exact (mul_eq_zero.1 h).resolve_right hzY
        have hX0' : D.X j (D.ψ i z' b) = 0 := by
          have h := D.hprod j (D.ψ i z' b) hz'.1.2.1
          rw [(D.psi_mem i hz'1).2.1, D.hτb] at h
          exact (mul_eq_zero.1 h).resolve_right hz'Y
        have hX : D.X j (D.ψ i z b) = D.X j (D.ψ i z' b) := by rw [hX0, hX0']
        have hinj := D.hinj j _ hz.1.2.1 _ hz'.1.2.1
          (by rw [(D.psi_mem i hz1).2.1, (D.psi_mem i hz'1).2.1]) hX hY
        exact psi_injOn D i hz1 hz'1 hinj
      not_both := fun i j z hz hboth => by
        rcases hboth with ⟨hxev, hyev⟩
        have hz1 : z ∈ ball (0 : ℂ) 1 := hz.1
        obtain ⟨ε1, hε1pos, hε1⟩ := Metric.eventually_nhds_iff_ball.1 (hxev.and hyev)
        have hcont : ContinuousAt (fun w : ℂ => D.ψ i w b) z :=
          (D.psi_cont i).continuousAt (isOpen_ball.mem_nhds hz1)
        obtain ⟨ε2, hε2pos, hε2⟩ := Metric.eventually_nhds_iff_ball.1
          (hcont.preimage_mem_nhds ((D.hOplus j).mem_nhds hz.2.1))
        obtain ⟨ε3, hε3pos, hε3⟩ := Metric.eventually_nhds_iff_ball.1 (isOpen_ball.mem_nhds hz1)
        set ε : ℝ := min (min ε1 ε2) ε3 with hεdef
        have hεpos : 0 < ε := lt_min (lt_min hε1pos hε2pos) hε3pos
        have hε1le : ε ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
        have hε2le : ε ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
        have hε3le : ε ≤ ε3 := min_le_right _ _
        set s : ℝ := ε / (2 * ((D.δ : ℝ) + 2)) with hsdef
        have hs : 0 < s := by
          rw [hsdef]
          apply div_pos hεpos
          positivity
        let w : Fin (D.δ + 1) → ℂ := fun k => z + (k : ℂ) * (s : ℂ)
        have hw_mem : ∀ k, w k ∈ ball z ε := by
          intro k
          rw [mem_ball, dist_eq_norm]
          have hsub : w k - z = (k : ℂ) * (s : ℂ) := by simp [w]
          rw [hsub, norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hs]
          have hk : (k : ℝ) ≤ (D.δ : ℝ) := by
            have h1 : (k : ℕ) ≤ D.δ := by
              have := k.isLt
              omega
            exact_mod_cast h1
          calc (k : ℝ) * s ≤ (D.δ : ℝ) * s := mul_le_mul_of_nonneg_right hk hs.le
            _ = (D.δ : ℝ) * (ε / (2 * ((D.δ : ℝ) + 2))) := by rw [hsdef]
            _ = ((D.δ : ℝ) * ε) / (2 * ((D.δ : ℝ) + 2)) := by ring
            _ < ε := by
              have hδ2 : (0 : ℝ) < 2 * ((D.δ : ℝ) + 2) := by positivity
              rw [div_lt_iff₀ hδ2]
              have hδnonneg : (0 : ℝ) ≤ (D.δ : ℝ) := by positivity
              nlinarith [hεpos, hδnonneg]
        have hw_inj : Function.Injective w := by
          intro k l hkl
          have h1 : (k : ℂ) * (s : ℂ) = (l : ℂ) * (s : ℂ) := by
            have h := hkl
            simp only [w] at h
            exact add_left_cancel h
          have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          have h2 : (k : ℂ) = (l : ℂ) := mul_right_cancel₀ hsC h1
          exact Fin.ext (by exact_mod_cast h2)
        have hw_ball : ∀ k, w k ∈ ball (0 : ℂ) 1 := fun k =>
          hε3 (w k) (lt_of_lt_of_le (hw_mem k) hε3le)
        have hw_O : ∀ k, D.ψ i (w k) b ∈ D.Oplus j := fun k =>
          hε2 (w k) (lt_of_lt_of_le (hw_mem k) hε2le)
        have hw_van : ∀ k, D.X j (D.ψ i (w k) b) = 0 ∧ D.Y j (D.ψ i (w k) b) = 0 := by
          intro k
          have hv := hε1 (w k) (lt_of_lt_of_le (hw_mem k) hε1le)
          change (Ξx D i j (w k, D.s0 + 0) = 0 ∧ Ξy D i j (w k, D.s0 + 0) = 0) at hv
          rw [hxval i j (w k), hyval i j (w k)] at hv
          exact hv
        have hw_notsmooth : ∀ k, D.ψ i (w k) b ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n)
            𝓘(ℝ, TotalModel g n) := fun k =>
          (D.hns j (D.ψ i (w k) b) (hw_O k)).mpr (hw_van k)
        let xk : Fin (D.δ + 1) → (F.obj b).val.curve.C := fun k =>
          (F.realise b).symm ⟨D.ψ i (w k) b, (D.psi_mem i (hw_ball k)).2.1⟩
        have hxk_real : ∀ k, (F.realise b (xk k)).val = D.ψ i (w k) b := fun k =>
          congrArg Subtype.val (Homeomorph.apply_symm_apply (F.realise b) _)
        have hxk_nodes : ∀ k, xk k ∈ (F.obj b).val.curve.nodes := by
          intro k
          rw [← not_mem_smoothLocus_iff_mem_nodes F b (xk k), hxk_real k]
          exact hw_notsmooth k
        have hmap : ∀ k, ∃ j0 : Fin D.δ, D.q j0 = xk k := fun k => D.hq_all (xk k) (hxk_nodes k)
        let jmap : Fin (D.δ + 1) → Fin D.δ := fun k => Classical.choose (hmap k)
        have hjmap : ∀ k, D.q (jmap k) = xk k := fun k => Classical.choose_spec (hmap k)
        have hcard : Fintype.card (Fin D.δ) < Fintype.card (Fin (D.δ + 1)) := by simp
        obtain ⟨k, l, hkl, hjk⟩ := Fintype.exists_ne_map_eq_of_card_lt jmap hcard
        have hxk_eq : xk k = xk l := by rw [← hjmap k, ← hjmap l, hjk]
        have hψeq : D.ψ i (w k) b = D.ψ i (w l) b := by
          rw [← hxk_real k, ← hxk_real l, hxk_eq]
        have hw_eq : w k = w l := psi_injOn D i (hw_ball k) (hw_ball l) hψeq
        exact hkl (hw_inj hw_eq)
      }
  have hLS : ND.LinearSolvable := by
    intro r hr1 hr2
    obtain ⟨C, hC, h1, h2⟩ := hlin r hr1 hr2
    dsimp only at h1 h2
    have hGc : ∀ i j, ND.Gc i j = D.G i j := by
      intro i j; funext z
      show D.Φ i j (z, D.s0 + 0) = D.G i j z
      rw [add_zero]; exact D.Φ_s0 i j z
    have hxbf : ∀ i j, ND.xb i j = D.Xb i j := by
      intro i j; funext z
      show Ξx D i j (z, D.s0 + 0) = D.X j (D.ψ i z b)
      exact hxval i j z
    have hybf : ∀ i j, ND.yb i j = D.Yb i j := by
      intro i j; funext z
      show Ξy D i j (z, D.s0 + 0) = D.Y j (D.ψ i z b)
      exact hyval i j z
    have hOv : ∀ i j, ND.overlap r i j =
        {z | z ∈ ball (0 : ℂ) r ∧ ∃ z' ∈ ball (0 : ℂ) r, D.ψ j z' b = D.ψ i z b} := by
      intro i j; ext z; constructor
      · rintro ⟨hzr, hΩ, hG⟩
        have hG' : ND.g i j z 0 = D.G i j z := by
          show D.Φ i j (z, D.s0 + 0) = D.G i j z
          rw [add_zero]; exact D.Φ_s0 i j z
        rw [hG'] at hG
        refine ⟨hzr, D.G i j z, hG, ?_⟩
        have h := (D.chart_mem j hΩ.2).2
        rw [(D.psi_mem i hΩ.1).2.1] at h
        exact h
      · rintro ⟨hzr, z', hz', hψ⟩
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr2.le hzr
        have hz'1 : z' ∈ ball (0 : ℂ) 1 := ball_subset_ball hr2.le hz'
        have hmem : D.ψ i z b ∈ D.W j := by
          rw [← hψ]; exact (D.psi_mem j hz'1).1
        refine ⟨hzr, ⟨hz1, hmem⟩, ?_⟩
        show D.Φ i j (z, D.s0 + 0) ∈ ball (0 : ℂ) r
        rw [add_zero, D.Φ_s0]
        show D.φ j (D.ψ i z b) ∈ ball (0 : ℂ) r
        rw [← hψ, (D.psi_mem j hz'1).2.2]
        exact hz'
    have hAx : ∀ i j, ND.Ax r i j =
        {z | z ∈ ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.X j (D.ψ i z b) ≠ 0} := by
      intro i j; ext z; constructor
      · rintro ⟨hzr, hzNm, hzX, hzb1, hzb2⟩
        have hx0 : ND.x i j z 0 = D.X j (D.ψ i z b) := hxval i j z
        have hy0 : ND.y i j z 0 = D.Y j (D.ψ i z b) := hyval i j z
        refine ⟨hzr, ?_, ?_⟩
        · rw [D.hO_eq j]
          exact ⟨hzNm.2.1, by rw [← hx0]; exact hzb1, by rw [← hy0]; exact hzb2⟩
        · rw [← hx0]; exact hzX
      · rintro ⟨hzr, hzO, hzX⟩
        rw [D.hO_eq j] at hzO
        obtain ⟨hzOp, hzb1, hzb2⟩ := hzO
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr2.le hzr
        have hx0 : ND.x i j z 0 = D.X j (D.ψ i z b) := hxval i j z
        have hy0 : ND.y i j z 0 = D.Y j (D.ψ i z b) := hyval i j z
        refine ⟨hzr, ⟨hz1, hzOp, ?_, ?_⟩, ?_, ?_, ?_⟩
        · exact lt_of_lt_of_le hzb1 (by linarith [D.hδr_lt])
        · exact lt_of_lt_of_le hzb2 (by linarith [D.hδr_lt])
        · rw [hx0]; exact hzX
        · rw [hx0]; exact hzb1
        · rw [hy0]; exact hzb2
    have hAy : ∀ i j, ND.Ay r i j =
        {z | z ∈ ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧ D.Y j (D.ψ i z b) ≠ 0} := by
      intro i j; ext z; constructor
      · rintro ⟨hzr, hzNm, hzY, hzb1, hzb2⟩
        have hx0 : ND.x i j z 0 = D.X j (D.ψ i z b) := hxval i j z
        have hy0 : ND.y i j z 0 = D.Y j (D.ψ i z b) := hyval i j z
        refine ⟨hzr, ?_, ?_⟩
        · rw [D.hO_eq j]
          exact ⟨hzNm.2.1, by rw [← hx0]; exact hzb1, by rw [← hy0]; exact hzb2⟩
        · rw [← hy0]; exact hzY
      · rintro ⟨hzr, hzO, hzY⟩
        rw [D.hO_eq j] at hzO
        obtain ⟨hzOp, hzb1, hzb2⟩ := hzO
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr2.le hzr
        have hx0 : ND.x i j z 0 = D.X j (D.ψ i z b) := hxval i j z
        have hy0 : ND.y i j z 0 = D.Y j (D.ψ i z b) := hyval i j z
        refine ⟨hzr, ⟨hz1, hzOp, ?_, ?_⟩, ?_, ?_, ?_⟩
        · exact lt_of_lt_of_le hzb1 (by linarith [D.hδr_lt])
        · exact lt_of_lt_of_le hzb2 (by linarith [D.hδr_lt])
        · rw [hy0]; exact hzY
        · rw [hx0]; exact hzb1
        · rw [hy0]; exact hzb2
    have hKS : ∀ (i j : Fin D.m) (v : BaseModel g n) (z : ℂ), z ∈ ND.overlap r i j →
        ND.KS i j v z = (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
          (fun s => D.φ j (D.ψ i z s)) b v) / deriv (D.G i j) z := by
      intro i j v z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := hz.2.1.1
      have hzW : D.ψ i z b ∈ D.W j := hz.2.1.2
      show fderiv ℂ (fun s => D.Φ i j (z, D.s0 + s)) 0 v / deriv (ND.Gc i j) z = _
      rw [mfderiv_eq_fderiv_shift_Φ D hz1 hzW v, hGc i j]
    have hKSx : ∀ (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ),
        z ∈ ND.Ax r i j →
        ND.KSx i j v z = (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
          (fun s => D.X j (D.ψ i z s)) b v) / deriv (D.Xb i j) z := by
      intro i j v z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := hz.2.1.1
      have hzW : D.ψ i z b ∈ D.Oplus j := hz.2.1.2.1
      show fderiv ℂ (fun s => Ξx D i j (z, D.s0 + s)) 0 v / deriv (ND.xb i j) z = _
      rw [mfderiv_eq_fderiv_shift_Ξx D hz1 hzW v, hxbf i j]
    have hKSy : ∀ (i : Fin D.m) (j : Fin D.δ) (v : BaseModel g n) (z : ℂ),
        z ∈ ND.Ay r i j →
        ND.KSy i j v z = (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
          (fun s => D.Y j (D.ψ i z s)) b v) / deriv (D.Yb i j) z := by
      intro i j v z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := hz.2.1.1
      have hzW : D.ψ i z b ∈ D.Oplus j := hz.2.1.2.1
      show fderiv ℂ (fun s => Ξy D i j (z, D.s0 + s)) 0 v / deriv (ND.yb i j) z = _
      rw [mfderiv_eq_fderiv_shift_Ξy D hz1 hzW v, hybf i j]
    have hdτ : ∀ (v : BaseModel g n) (j : Fin D.δ),
        ND.dτ v j = (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b v) := by
      intro v j
      show fderiv ℂ (fun s => D.τ j ((chartAt (BaseModel g n) b).symm (D.s0 + s))) 0 v = _
      have hdiff : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (D.τ j) b :=
        ((D.hτ j).contMDiffAt (D.hVn.mem_nhds D.hbVn)).mdifferentiableAt le_top
      exact fderiv_centred D (D.τ j) hdiff v
    have hδw_eq : ∀ (w : Fin D.m → ℂ → ℂ) (i j : Fin D.m) (z : ℂ),
        ND.δw w i j z = w j (D.G i j z) / deriv (D.G i j) z - w i z := by
      intro w i j z
      show w j (ND.Gc i j z) / deriv (ND.Gc i j) z - w i z = _
      rw [hGc i j]
    have hδx_eq : ∀ (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ) (z : ℂ),
        ND.δx w u i j z = u j (D.Xb i j z) / deriv (D.Xb i j) z - w i z := by
      intro w u i j z
      show u j (ND.xb i j z) / deriv (ND.xb i j) z - w i z = _
      rw [hxbf i j]
    have hδy_eq : ∀ (w : Fin D.m → ℂ → ℂ) (u : Fin D.δ → ℂ → ℂ) (i : Fin D.m) (j : Fin D.δ) (z : ℂ),
        ND.δy w u i j z = u j (D.Yb i j z) / deriv (D.Yb i j) z - w i z := by
      intro w u i j z
      show u j (ND.yb i j z) / deriv (ND.yb i j) z - w i z = _
      rw [hybf i j]
    refine ⟨C, hC, ?_, ?_⟩
    · intro M z hzDat hθ hθx hθy hs
      obtain ⟨v, w, u, uy, hVF, hVFBu, hVFBuy, hv, hw, hu, hsol1, hsol2, hsol3, hsd⟩ :=
        h1 M (fun i j => z.θ i j) (fun i j => z.θx i j) (fun i j => z.θy i j)
          (fun j => z.s j)
          (fun i j => by rw [← hOv i j]; exact hzDat.1 i j)
          (fun i j z' hz' => hθ i j z' (by rw [hOv i j]; exact hz'))
          (fun i j k z' hz1 hz2 => by
            have h1' : z' ∈ ND.overlap r i j := by rw [hOv i j]; exact hz1
            have h2' : z' ∈ ND.overlap r i k := by rw [hOv i k]; exact hz2
            have h := hzDat.2.1 i j k z' h1' h2'
            rw [hGc i j] at h
            exact h)
          (fun i j => ⟨by rw [← hAx i j]; exact (hzDat.2.2.1 i j).1,
            by rw [← hAy i j]; exact (hzDat.2.2.1 i j).2⟩)
          (fun i j z' hz' => hθx i j z' (by rw [hAx i j]; exact hz'))
          (fun i j z' hz' => hθy i j z' (by rw [hAy i j]; exact hz'))
          (fun i j k z' hz1 hz2 => by
            have h1' : z' ∈ ND.overlap r i j := by rw [hOv i j]; exact hz1
            have h2' : z' ∈ ND.Ax r i k := by rw [hAx i k]; exact hz2
            have h := hzDat.2.2.2.1 i j k z' h1' h2'
            rw [hGc i j] at h
            exact h)
          (fun i j k z' hz1 hz2 => by
            have h1' : z' ∈ ND.overlap r i j := by rw [hOv i j]; exact hz1
            have h2' : z' ∈ ND.Ay r i k := by rw [hAy i k]; exact hz2
            have h := hzDat.2.2.2.2 i j k z' h1' h2'
            rw [hGc i j] at h
            exact h)
          hs
      refine ⟨⟨v, w, u, uy⟩, ⟨hVF, hVFBu, hVFBuy⟩, hv, hw, hu, ?_, ?_, ?_, ?_⟩
      · intro i j z' hz'
        have hz1 : z' ∈ {z | z ∈ ball (0 : ℂ) r ∧
            ∃ z' ∈ ball (0 : ℂ) r, D.ψ j z' b = D.ψ i z b} := by rw [← hOv i j]; exact hz'
        have h := hsol1 i j z' hz1
        rw [hKS i j v z' hz', hδw_eq w i j z']
        exact h
      · intro i j z' hz'
        have hz1 : z' ∈ {z | z ∈ ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧
            D.X j (D.ψ i z b) ≠ 0} := by rw [← hAx i j]; exact hz'
        have h := hsol2 i j z' hz1
        rw [hKSx i j v z' hz', hδx_eq w u i j z']
        exact h
      · intro i j z' hz'
        have hz1 : z' ∈ {z | z ∈ ball (0 : ℂ) r ∧ D.ψ i z b ∈ D.O j ∧
            D.Y j (D.ψ i z b) ≠ 0} := by rw [← hAy i j]; exact hz'
        have h := hsol3 i j z' hz1
        rw [hKSy i j v z' hz', hδy_eq w uy i j z']
        exact h
      · intro j
        rw [hdτ v j]
        exact hsd j
    · intro x hAdm hHom
      obtain ⟨hVF, hVFBu, hVFBuy⟩ := hAdm
      have hzero := h2 x.v x.w x.u x.uy hVF hVFBu hVFBuy
        (fun i j z' hz' => by
          have h1' : z' ∈ ND.overlap r i j := by rw [hOv i j]; exact hz'
          have h := hHom.1 i j z' h1'
          rw [hKS i j x.v z' h1', hδw_eq x.w i j z'] at h
          exact h)
        (fun i j z' hz' => by
          have h1' : z' ∈ ND.Ax r i j := by rw [hAx i j]; exact hz'
          have h := hHom.2.1 i j z' h1'
          rw [hKSx i j x.v z' h1', hδx_eq x.w x.u i j z'] at h
          exact h)
        (fun i j z' hz' => by
          have h1' : z' ∈ ND.Ay r i j := by rw [hAy i j]; exact hz'
          have h := hHom.2.2.1 i j z' h1'
          rw [hKSy i j x.v z' h1', hδy_eq x.w x.uy i j z'] at h
          exact h)
        (fun j => by
          have h := hHom.2.2.2 j
          rwa [hdτ x.v j] at h)
      exact hzero
  refine ⟨ND, hLS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rfl
  · intro i; exact Iff.rfl
  · rfl
  · intro i j; rfl
  · intro i j; rfl
  · intro i j z s; rfl
  · intro i j z s; rfl
  · intro i j z s; rfl
  · intro i j z s; rfl
  · intro i j z s; rfl
  · intro i j z s; rfl
  · intro j s; rfl
  · intro j s; rfl
