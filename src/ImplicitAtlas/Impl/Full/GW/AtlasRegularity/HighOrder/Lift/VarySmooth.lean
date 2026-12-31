import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter

/-!
# Joint high-order regularity of `vary c`

Under `EL.evaluationOrder k (max 1 l) p`, the coordinate components of `M.ξ t` are jointly
`C^{max 1 l}` in `(t, y)` on `Set.univ ×ˢ M.H.core i`. Composing with `Coords.liftPoint` and the
smooth local addition `c.exp` yields an open neighborhood `R ⊆ c.radius` of `0` on which
`(z, t) ↦ vary c t (a.domain.curve.ν z)` is jointly `C^{max 1 l}` on `a.domain.curve.N × R`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Filter Metric MeasureTheory

variable {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M_symp : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M_symp} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Pointwise Sobolev condition at order `m` from `EL.evaluationOrder k m p`. -/
theorem pointwise_of_order {m : ℕ} (hord : EL.evaluationOrder k m p) :
    EL.ChartSobolevPointwiseCondition k m (ENNReal.ofReal p) :=
  ((EL.evaluationOrder_iff_pointwise k m p).1 hord).2

/-- Each coordinate component of a complete direction is `C^m` on its core. -/
theorem contDiffOn_components_order {m : ℕ} (hord : EL.evaluationOrder k m p)
    (M : Model a k p) (t : M.U) (i : Fin M.H.count) (j : Fin M.H.dim) :
    ContDiffOn ℝ (m : ℕ) (M.H.source (M.ξ t) i j) (M.H.core i) := by
  have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ i j
  obtain ⟨F, hF, hae⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (M.H.core i) (M.H.isOpen i) k m (ENNReal.ofReal p) (Coords.sobolevExponent M)
      (pointwise_of_order hord) _ hs.1
  have hFm : ContDiffOn ℝ (m : ℕ) F (M.H.core i) := by exact_mod_cast hF
  have heq : EqOn (M.H.source (M.ξ t) i j) F (M.H.core i) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae (M.H.isOpen i) hs.2 hFm.continuousOn
  exact hFm.congr heq

/-- Each coordinate component `(t, y) ↦ M.H.source (M.ξ t) i j y` is jointly `C^m` on
`Set.univ ×ˢ M.H.core i`. -/
theorem contDiffOn_source_joint {m : ℕ} (hord : EL.evaluationOrder k m p)
    (M : Model a k p) (i : Fin M.H.count) (j : Fin M.H.dim) :
    ContDiffOn ℝ (m : ℕ)
      (fun q : M.U × EL.PlaneCoord => M.H.source (M.ξ q.1) i j q.2)
      (Set.univ ×ˢ M.H.core i) := by
  apply ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter.contDiffOn_of_linear_first
    (M.H.core i) (M.H.isOpen i) m
  · intro y _ t₁ t₂
    change M.H.source (M.ξ (t₁ + t₂)) i j y =
      M.H.source (M.ξ t₁) i j y + M.H.source (M.ξ t₂) i j y
    rw [map_add]
    exact Impl.components_add M.H _ _ i j y
  · intro y _ r t
    change M.H.source (M.ξ (r • t)) i j y = r * M.H.source (M.ξ t) i j y
    rw [_root_.map_smul]
    exact Impl.components_smul M.H r _ i j y
  · intro t
    exact contDiffOn_components_order hord M t i j
  · intro y₀ hy₀
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen i) y₀ hy₀
    set ε := ρ / 2 with hε_def
    have hε : 0 < ε := half_pos hρ
    have hcl_sub : closedBall y₀ ε ⊆ M.H.core i :=
      (closedBall_subset_ball (half_lt_self hρ)).trans hsub
    have hK : IsCompact (closedBall y₀ ε) := isCompact_closedBall y₀ ε
    have hclB : closure (ball y₀ ε) ⊆ closedBall y₀ ε := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball y₀ ε) (M.H.core i) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans hcl_sub⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (M.H.core i) (M.H.isOpen i) k m (ENNReal.ofReal p) (Coords.sobolevExponent M)
        (pointwise_of_order hord) (ball y₀ ε) isOpen_ball hrc
    refine ⟨ε / 2, half_pos hε, C, hC,
      (closedBall_subset_closedBall (half_le_self hε.le)).trans hcl_sub,
      fun t d hd y hy => ?_⟩
    have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ i j
    have hy_cl : y ∈ closure (ball y₀ ε) :=
      subset_closure (closedBall_subset_ball (half_lt_self hε) hy)
    have hb := (hC' _ hs.1 (contDiffOn_components_order hord M t i j) y hy_cl).2 d hd
    exact hb.trans (mul_le_mul_of_nonneg_left (Coords.norm_component_le M t i j) hC.le)

/-- Joint `C^{max 1 l}` smoothness of `(z, t) ↦ vary c t (a.domain.curve.ν z)` on a shrunken
open neighborhood `R ⊆ c.radius` of `0`. -/
theorem exists_vary_contMDiffOn {l : ℕ} (hord : EL.evaluationOrder k (max 1 l) p)
    (M : Model a k p) (c : Coordinates M) :
    letI := J.ac.manifold
    ∀ {O : Set (TangentBundle 𝓘(ℝ, E) X)}, IsOpen O →
    (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ O) →
    ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun t : TangentBundle 𝓘(ℝ, E) X => c.exp t.1 t.2) O →
    ∃ R : Set M.U, IsOpen R ∧ (0 : M.U) ∈ R ∧ R ⊆ c.radius ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) (max 1 l : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R) := by
  classical
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro O hO h0 hexp
  have hloc : ∀ z : a.domain.curve.N, ∃ i : Fin M.H.count, ∃ r : ℝ, 0 < r ∧
      z ∈ (M.H.coord i).source ∧ closedBall (M.H.coord i z) r ⊆ M.H.core i := by
    intro z
    obtain ⟨i, hz, hc⟩ := M.H.covers z
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen i) _ hc
    exact ⟨i, ρ / 2, half_pos hρ, hz, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose idx r hr hsrc hball using hloc
  have hsmall : ∀ z : a.domain.curve.N, ∃ δ : ℝ, 0 < δ ∧ ∀ t : M.U, ‖t‖ < δ →
      ∀ y ∈ ball (M.H.coord (idx z) z) (r z),
        Coords.liftPoint M (idx z) (y, fun j => M.H.source (M.ξ t) (idx z) j y) ∈ O := by
    intro z
    have hK : IsCompact (closedBall (M.H.coord (idx z) z) (r z)) := isCompact_closedBall _ _
    have hclB : closure (ball (M.H.coord (idx z) z) (r z))
        ⊆ closedBall (M.H.coord (idx z) z) (r z) := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball (M.H.coord (idx z) z) (r z)) (M.H.core (idx z)) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans (hball z)⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (M.H.core (idx z)) (M.H.isOpen (idx z)) k 0 (ENNReal.ofReal p) (Coords.sobolevExponent M)
        (Coords.pointwise_zero M) (ball (M.H.coord (idx z) z) (r z)) isOpen_ball hrc
    obtain ⟨ε, hε, htube⟩ := Coords.exists_tube M (idx z) hO h0 hK (hball z)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht y hy => ?_⟩
    refine htube y (ball_subset_closedBall hy) _ ((pi_norm_lt_iff hε).2 fun j => ?_)
    have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ (idx z) j
    have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.source (M.ξ t) (idx z) j) (M.H.core (idx z)) := by
      exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hC' _ hs.1 hc0 y (subset_closure hy)).1
    calc ‖M.H.source (M.ξ t) (idx z) j y‖
        ≤ C * EL.chartSobolevNorm (M.H.core (idx z)) k (ENNReal.ofReal p)
            (M.H.source (M.ξ t) (idx z) j) := hb
      _ ≤ C * ‖t‖ := mul_le_mul_of_nonneg_left (Coords.norm_component_le M t (idx z) j) hC.le
      _ ≤ (C + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  choose δ hδ hin using hsmall
  have hopen : ∀ z : a.domain.curve.N, IsOpen ((M.H.coord (idx z)).source ∩
      M.H.coord (idx z) ⁻¹' ball (M.H.coord (idx z) z) (r z)) :=
    fun z => (M.H.coord (idx z)).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun z _ => mem_iUnion.2 ⟨z, hsrc z, mem_ball_self (hr z)⟩)
  set R : Set M.U := c.radius ∩ ⋂ z ∈ s, ball (0 : M.U) (δ z) with hR_def
  have hR_open : IsOpen R :=
    c.isOpen.inter (isOpen_biInter_finset fun _ _ => isOpen_ball)
  have h0R : (0 : M.U) ∈ R :=
    ⟨c.zero_mem, mem_iInter₂.2 fun z _ => mem_ball_self (hδ z)⟩
  refine ⟨R, hR_open, h0R, inter_subset_left, fun q hq => ?_⟩
  obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs (mem_univ q.1))
  set i := idx z
  set W : Set (a.domain.curve.N × M.U) :=
    ((M.H.coord i).source ∩ M.H.coord i ⁻¹' ball (M.H.coord i z) (r z)) ×ˢ R with hW_def
  have hW_open : IsOpen W := (hopen z).prod hR_open
  have hqW : q ∈ W := ⟨hz', hq.2⟩
  have hW_sub : W ⊆ Set.univ ×ˢ R := fun p hp => ⟨mem_univ _, hp.2⟩
  set Φ : a.domain.curve.N × M.U → EL.PlaneCoord × (Fin M.H.dim → ℝ) :=
    fun p => (M.H.coord i p.1, fun j => M.H.source (M.ξ p.2) i j (M.H.coord i p.1))
  have hcoord : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, EL.PlaneCoord) (max 1 l : ℕ)
      (fun p : a.domain.curve.N × M.U => M.H.coord i p.1) W :=
    ((M.H.smooth i).of_le (mod_cast le_top)).comp contMDiffOn_fst fun p hp => hp.1.1
  have hcomp_pi : ContDiffOn ℝ (max 1 l : ℕ)
      (fun u : M.U × EL.PlaneCoord => fun j : Fin M.H.dim => M.H.source (M.ξ u.1) i j u.2)
      (Set.univ ×ˢ M.H.core i) :=
    contDiffOn_pi.2 fun j => contDiffOn_source_joint hord M i j
  have hpair_u : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, M.U × EL.PlaneCoord) (max 1 l : ℕ)
      (fun p : a.domain.curve.N × M.U => (p.2, M.H.coord i p.1)) W :=
    contMDiffOn_snd.prod_mk_space hcoord
  have hsnd : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, Fin M.H.dim → ℝ) (max 1 l : ℕ)
      (fun p : a.domain.curve.N × M.U => fun j => M.H.source (M.ξ p.2) i j (M.H.coord i p.1)) W :=
    hcomp_pi.contMDiffOn.comp hpair_u fun p hp =>
      ⟨mem_univ _, hball z (ball_subset_closedBall hp.1.2)⟩
  have hΦ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
      𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) (max 1 l : ℕ) Φ W :=
    hcoord.prod_mk_space hsnd
  have hlift : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E).tangent (max 1 l : ℕ)
      (fun p => Coords.liftPoint M i (Φ p)) W :=
    ((Coords.contMDiffOn_liftPoint M i).of_le (mod_cast le_top)).comp hΦ fun p hp =>
      ⟨hball z (ball_subset_closedBall hp.1.2), mem_univ _⟩
  have hcomp : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, E) (max 1 l : ℕ)
      (fun p => c.exp (Coords.liftPoint M i (Φ p)).1 (Coords.liftPoint M i (Φ p)).2) W := by
    refine (hexp.of_le (mod_cast le_top)).comp hlift fun p hp => ?_
    have htp : ‖p.2‖ < δ z := mem_ball_zero_iff.1 (mem_iInter₂.1 hp.2.2 z hz)
    exact hin z p.2 htp (M.H.coord i p.1) hp.1.2
  have heq : EqOn (fun p : a.domain.curve.N × M.U => vary c p.2 (a.domain.curve.ν p.1))
      (fun p => c.exp (Coords.liftPoint M i (Φ p)).1 (Coords.liftPoint M i (Φ p)).2) W := by
    intro p hp
    have hlp : Coords.liftPoint M i (Φ p) =
        ⟨a.u (a.domain.curve.ν p.1), M.ξ p.2 (a.domain.curve.ν p.1)⟩ :=
      Coords.liftPoint_eq M i (fun w => M.ξ p.2 (a.domain.curve.ν w))
        hp.1.1 (hball z (ball_subset_closedBall hp.1.2))
    show c.exp (a.u (a.domain.curve.ν p.1)) (M.ξ p.2 (a.domain.curve.ν p.1)) = _
    change _ = (fun t : TangentBundle 𝓘(ℝ, E) X => c.exp t.1 t.2) (Coords.liftPoint M i (Φ p))
    rw [hlp]
  exact ((hcomp.congr heq).contMDiffAt (hW_open.mem_nhds hqW)).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
