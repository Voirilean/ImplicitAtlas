import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeDeriv
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeCont
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.RegularLoc
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak

/-!
# Local `W^{k,2}` Lifting Across Unsmoothed Nodes via `ChartNodeRemovability`

At any unsmoothed node preimage `y₀ ∈ B.bundle.S.core b`, combines:
- continuity across `y₀` (`NodeCont.node_continuousAt`),
- `C^2` regularity on the punctured ball `U \ {y₀}` (`RegularLoc.regular_local_sobolev`),
- the smooth elliptic operator `nodeOp` (`NodeOp.nodeOp_smoothEllipticOn`),
- the pointwise linearized PDE on `U \ {y₀}` (`NodeDeriv.nodeOp_applySmooth_eq`),
- the continuous `W^{k-1,2}` representative of `RY.sec η b` (`representativeEmbedding`),
- classical-to-weak conversion (`weak_of_classical`), and
- `ChartNodeRemovability` (`localEllipticAnalysis.2.2.2.2`),
to conclude `IsChartSobolevVec V g.D.k 2 (coordField g w p B x b)` on a neighborhood `V` of `y₀`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

private lemma isSobolevExponent_two_nl : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, ENNReal.ofNat_lt_top⟩

/-- Local `W^{k,2}` regularity of `coordField g w p B x b` on an open neighborhood of an
unsmoothed node preimage `y₀ ∈ B.bundle.S.core b`, assuming `(w.f p).D x = inc.j η`. -/
theorem node_local_sobolev {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {C_emb r_emb : ℝ} (hC_emb : 0 < C_emb) (hr_emb : 0 < r_emb)
    (hdom_ball : ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r_emb → ξ ∈ w.dom p)
    (B : BundleData I g p) (hsm : FrameSmooth B)
    {Wsp Ysp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
    [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (inc : CanonicalInclusions I g w p B RW RY evP evM evQ)
    {x : (w.f p).X} {η : Ysp} (hDx : (w.f p).D x = inc.j η)
    (hemb_node : ∀ j, let a := p.1 j
      let f := g.neckField p (w.fld p x) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_emb * ‖x‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_emb * Real.exp (-g.D.δ * kind.region.distance y) * ‖x‖)
    (b : B.A) {y₀ : PlaneCoord} (hy₀_core : y₀ ∈ B.bundle.S.core b)
    (hnotreg : (point g p ((B.bundle.S.chart b).symm y₀)).val ∉ g.D.reg) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ B.bundle.S.core b ∧
      IsChartSobolevVec V g.D.k 2 (coordField g w p B x b) := by
  letI := I.J.ac.manifold
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hcore_tgt : B.bundle.S.core b ⊆ (B.bundle.S.chart b).target :=
    subset_closure.trans (B.bundle.S.relCompact_core b).2
  have hy₀_tgt : y₀ ∈ (B.bundle.S.chart b).target := hcore_tgt hy₀_core
  set z₀N := (B.bundle.S.chart b).symm y₀
  set z₀ := toRiem g p z₀N
  obtain ⟨cd⟩ := exists_nodeCoordData hg hp
    (by rwa [← point_eq_norm_nu] : ((g.D.norm p).ν z₀).val ∉ g.D.reg)
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let ψ : PlaneCoord → g.D.Riem p := fun y => toRiem g p ((B.bundle.S.chart b).symm y)
  let wChart : PlaneCoord → ℂ := fun y => φ (ψ y) - φ z₀
  set x₀ : I.X := nodeBaseX B b y₀
  have hψ_cont : ContinuousOn ψ (B.bundle.S.chart b).target :=
    (toRiem_chart_symm_contMDiffOn B b).continuousOn
  have hu_cont : ContinuousOn (nodeBaseX B b) (B.bundle.S.chart b).target :=
    (B.smooth_u.comp_contMDiffOn (chart_symm_contMDiffOn B b)).continuousOn
  -- Open neighborhood `Ω` of `y₀` inside `core b` mapping into `cd.ρ`-ball and `chartAt I.V x₀`.
  let Ω₁ : Set PlaneCoord := B.bundle.S.core b ∩ ψ ⁻¹' φ.source
  have hΩ₁_open : IsOpen Ω₁ :=
    (hψ_cont.mono hcore_tgt).isOpen_inter_preimage (B.bundle.S.isOpen_core b)
      (isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hwChart_cont : ContinuousOn wChart Ω₁ :=
    ((continuousOn_extChartAt (I := 𝓘(ℝ, ℂ)) z₀).comp (hψ_cont.mono (inter_subset_left.trans hcore_tgt))
      (fun _ hy => hy.2)).sub continuousOn_const
  let Ω : Set PlaneCoord := (Ω₁ ∩ wChart ⁻¹' Metric.ball 0 cd.ρ) ∩
    (nodeBaseX B b) ⁻¹' (chartAt I.V x₀).source
  have hΩ_open : IsOpen Ω := by
    have hA : IsOpen (Ω₁ ∩ wChart ⁻¹' Metric.ball 0 cd.ρ) :=
      hwChart_cont.isOpen_inter_preimage hΩ₁_open Metric.isOpen_ball
    exact (hu_cont.mono (inter_subset_left.trans (inter_subset_left.trans hcore_tgt))).isOpen_inter_preimage
      hA (chartAt I.V x₀).open_source
  have hy₀Ω : y₀ ∈ Ω := by
    refine ⟨⟨⟨hy₀_core, mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀⟩, ?_⟩, mem_chart_source I.V x₀⟩
    change wChart y₀ ∈ Metric.ball 0 cd.ρ
    have : wChart y₀ = 0 := by simp [wChart, ψ, z₀, z₀N]
    rw [this]; exact Metric.mem_ball_self cd.hρ_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀Ω
  let U : Set PlaneCoord := Metric.ball y₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hy₀U : y₀ ∈ U := Metric.mem_ball_self hr_pos
  have hU_core : U ⊆ B.bundle.S.core b := fun y hy => (hr_sub hy).1.1.1
  have hU_tgt : U ⊆ (B.bundle.S.chart b).target := hU_core.trans hcore_tgt
  have hU_x₀ : ∀ y ∈ U, nodeBaseX B b y ∈ (chartAt I.V x₀).source := fun y hy => (hr_sub hy).2
  -- On `U \ {y₀}`, every point is regular and lies in `g.c.middle p 1`.
  have hwChart_ne : ∀ y ∈ U, y ≠ y₀ → wChart y ≠ 0 := by
    intro y hy hne h0
    have hψ_src : ψ y ∈ φ.source := (hr_sub hy).1.1.2
    have hφ_eq : φ (ψ y) = φ z₀ := sub_eq_zero.mp h0
    have hψ_eq : ψ y = z₀ := by
      rw [← φ.left_inv hψ_src, ← φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀), hφ_eq]
    have hz_eq : (B.bundle.S.chart b).symm y = z₀N := (g.D.S.P.norm (g.D.base p)).injective hψ_eq
    have hy_eq : y = y₀ := by
      have := congrArg (B.bundle.S.chart b) hz_eq
      rwa [(B.bundle.S.chart b).right_inv (hU_tgt hy),
        (B.bundle.S.chart b).right_inv hy₀_tgt] at this
    exact hne hy_eq
  have hU_punct : ∀ y ∈ U \ {y₀},
      (point g p ((B.bundle.S.chart b).symm y)).val ∈ g.D.reg ∧
      point g p ((B.bundle.S.chart b).symm y) ∈ g.c.middle p 1 := by
    rintro y ⟨hyU, hyne⟩
    have hw_mem : wChart y ∈ Metric.ball (0 : ℂ) cd.ρ \ {0} :=
      ⟨(hr_sub hyU).1.2, hwChart_ne y hyU (by simpa using hyne)⟩
    have hzc : φ.symm (wChart y + φ z₀) = ψ y := by
      simp only [wChart, sub_add_cancel]; exact φ.left_inv (hr_sub hyU).1.1.2
    have h1 := cd.hreg (wChart y) hw_mem
    have h2 := cd.hmid (wChart y) hw_mem
    rw [hzc] at h1 h2
    exact ⟨by rwa [point_eq_norm_nu], by rwa [point_eq_norm_nu]⟩
  -- Continuity of `u := coordField g w p B x b` on `U`, and `C^2` on `U \ {y₀}`.
  let u := coordField g w p B x b
  have hu_c2_punct : ContDiffOn ℝ 2 u (U \ {y₀}) := by
    intro y hy
    obtain ⟨Vy, hVy_open, hyVy, _, _, hVy_c2, _⟩ :=
      regular_local_sobolev hg hp hsp B hsm x b (hU_tgt hy.1) (hU_punct y hy).1
    exact (hVy_c2.contDiffAt (hVy_open.mem_nhds hyVy)).contDiffWithinAt
  have hu_cont : ContinuousOn u U := by
    intro y hy
    by_cases hy0 : y = y₀
    · subst hy0
      exact (node_continuousAt hg hp hsp B hC_emb hemb_node b hy₀_tgt hnotreg).continuousWithinAt
    · exact ((hu_c2_punct.contDiffAt ((hU_open.sdiff isClosed_singleton).mem_nhds
        ⟨hy, by simpa using hy0⟩)).continuousAt).continuousWithinAt
  -- Continuous `W^{k-1,2}_loc` representative `η_rep` of `RY.sec η b` on `U`.
  have hRY_U : IsChartSobolevVec U (g.D.k - 1) 2 (RY.sec η b) :=
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
      (B.bundle.S.core b) U hU_open hU_core (g.D.k - 1) 2 ((RY.mem η).2 b)
  have hcond : ChartSobolevPointwiseCondition (g.D.k - 1) 0 2 := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hk5 : (5 : ℝ) ≤ ((g.D.k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ g.D.k - 1 by omega)
    rw [h2, Nat.cast_zero]; linarith
  have hrep : ∀ i, HasChartCkRepresentative U 0 (fun y => RY.sec η b y i) := fun i =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      U hU_open (g.D.k - 1) 0 2 isSobolevExponent_two_nl hcond _ (hRY_U i)
  choose F hF_cd hF_ae using hrep
  let η_rep : PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ := fun y i => F i y
  have hη_cont : ContinuousOn η_rep U :=
    continuousOn_pi.2 fun i => (hF_cd i).continuousOn
  have hη_ae_RY : RY.sec η b =ᵐ[volume.restrict U] η_rep := by
    filter_upwards [ae_all_iff.2 hF_ae] with y hy; exact funext hy
  have hη_loc : IsChartSobolevLocVec U (g.D.k - 1) 2 η_rep := fun i W hW hWrc =>
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1 W hW (g.D.k - 1) 2
      isSobolevExponent_two_nl _ _
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWrc.2) (hF_ae i))
      (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
        U W hW (subset_closure.trans hWrc.2) (g.D.k - 1) 2 hRY_U i)).1
  -- Weak equation on `U \ {y₀}` via `weak_of_classical` and `nodeOp_applySmooth_eq`.
  let D_op := nodeOp B b x₀ g
  have hD_ell : D_op.SmoothEllipticOn U := nodeOp_smoothEllipticOn B b x₀ hg hsm hU_open hU_tgt hU_x₀
  have hU_punct_open : IsOpen (U \ {y₀}) := hU_open.sdiff isClosed_singleton
  have hD_ell_punct : D_op.SmoothEllipticOn (U \ {y₀}) :=
    ⟨fun d i j m => (hD_ell.1 d i j m).mono diff_subset,
     fun i j m => (hD_ell.2.1 i j m).mono diff_subset,
     fun y hy => hD_ell.2.2 y hy.1⟩
  have hη_ae_op : η_rep =ᵐ[volume.restrict (U \ {y₀})] D_op.applySmooth u := by
    have hsub : U \ {y₀} ⊆ U := Set.diff_subset
    have hj := ae_restrict_of_ae_restrict_of_subset (hsub.trans hU_core) (inc.j_form η b)
    have hη_p := ae_restrict_of_ae_restrict_of_subset hsub hη_ae_RY
    filter_upwards [ae_restrict_mem hU_punct_open.measurableSet, hη_p, hj] with y hy h1 h2
    rw [← h1, h2]
    have hcf : (let z := (B.bundle.S.chart b).symm y
        (B.e b z).symm (w.form p (inc.j η) (g.D.S.P.norm (g.D.base p) z)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
            (fun u' => g.D.S.P.norm (g.D.base p) ((B.bundle.S.chart b).symm u')) y (planeDir 0)))) =
        coordForm g w p B ((w.f p).D x) b y := by
      simp only [coordForm, toRiem, hDx]
    exact hcf.trans (nodeOp_applySmooth_eq hg hp heq hr_emb hdom_ball B hsm x b x₀ hU_open hU_tgt hU_x₀ hy.1
      (hU_punct y hy).1 (hU_punct y hy).2
      (hu_c2_punct.contDiffAt (hU_punct_open.mem_nhds hy))).symm
  have hweak_punct : D_op.WeakEquation (U \ {y₀}) u η_rep :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.weak_of_classical
      hU_punct_open D_op hD_ell_punct
      (fun i => (contDiffOn_pi.mp hu_c2_punct i).of_le (by norm_num))
      Filter.EventuallyEq.rfl hη_ae_op
  -- Apply `ChartNodeRemovability` across `{y₀}`!
  have hrem := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.localEllipticAnalysis.2.2.2.2
    D_op U {y₀} hU_open hD_ell (Set.finite_singleton y₀) (Set.singleton_subset_iff.mpr hy₀U)
    g.D.k hk6 u η_rep hu_cont hη_cont hη_loc hweak_punct
  let V : Set PlaneCoord := Metric.ball y₀ (r / 2)
  have hV_rc : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
     Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  exact ⟨V, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    (Metric.ball_subset_ball (by linarith)).trans hU_core,
    fun i => hrem.2 i V Metric.isOpen_ball hV_rc⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
