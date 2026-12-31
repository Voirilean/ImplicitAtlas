import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.NonNodal

/-!
# Disc Holomorphy, Local Energy Convergence, and CR Equation at Non-Nodal Points

Applies `GW.GromovLocal.Basic.proved GT.M_big GT.J_big` (`meanValue` and `compactness`) together
with `S.NoConcentration` and `GT.holomorphic_and_energy` to prove that `LS.discLim Dc` is
`GT.J_big`-holomorphic with local energy convergence on compact subsets, and deduces
`CRAt GT.J_big LS.lift x` at every non-nodal point `x ∈ W`.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

namespace LiftSlice

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
  {C0 : FloerInteriorC0Limit S Dom ML}
  {LP : LimPatch S Dom ML C0} {GT : FloerGraphTarget σ}
  {i : Fin Dom.k} {c : Dom.tree.Branch} {s₀ : ℝ}
  (LS : LiftSlice LP GT i c s₀)

/-- On a sufficiently small disc around a non-nodal point in `W`, `LS.discLim Dc` is
`GT.J_big`-holomorphic and the energies of `LS.discSeq Dc k` converge on every compact subset. -/
theorem disc_holomorphic (hNC : S.NoConcentration) (hc : Dom.tree.pieceOf c = i)
    {W : Set AN.RiemannSphere} (hW : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
    (hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2)
    (Dc : DiscChart LP.P LP.b0) {x₀ : AN.RiemannSphere} (hx₀W : x₀ ∈ W)
    (hq0 : LP.qLim Dc 0 = (c, x₀)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, (LP.qLim Dc z).2 ∈ W) ∧
      GW.HolomorphicOn GT.J_big (LS.discLim Dc) (Metric.ball (0 : ℂ) r₀) ∧
      ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) r₀ →
        Tendsto (fun k => GW.localEnergy GT.J_big (LS.discSeq Dc k) Q) atTop
          (𝓝 (GW.localEnergy GT.J_big (LS.discLim Dc) Q)) := by
  haveI := GT.M_big.compact
  haveI := GT.M_big.hausdorff
  have hJ : GW.LocalFacts GT.J_big := GW.GromovLocal.Basic.proved GT.M_big GT.J_big
  obtain ⟨δ_mv, C_mv, hδ_mv, hC_mv, hmv⟩ := hJ.meanValue
  have hCu : 0 < GT.C_upper := GT.C_upper_pos
  -- Choose ε > 0 so C_upper * (2 * ε)^2 ≤ δ_mv / 2 and ε < 1/2
  let ε : ℝ := min (1 / 4) (Real.sqrt (δ_mv / (2 * GT.C_upper)) / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_sq : GT.C_upper * (2 * ε) ^ 2 ≤ δ_mv / 2 := by
    have h1 : ε ≤ Real.sqrt (δ_mv / (2 * GT.C_upper)) / 4 := min_le_right _ _
    have h2 : (2 * ε) ^ 2 ≤ (Real.sqrt (δ_mv / (2 * GT.C_upper)) / 2) ^ 2 := by nlinarith
    have h3 : (Real.sqrt (δ_mv / (2 * GT.C_upper)) / 2) ^ 2 = (δ_mv / (2 * GT.C_upper)) / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [h3] at h2
    have h4 : GT.C_upper * (2 * ε) ^ 2 ≤ GT.C_upper * ((δ_mv / (2 * GT.C_upper)) / 4) :=
      mul_le_mul_of_nonneg_left h2 hCu.le
    have h5 : GT.C_upper * ((δ_mv / (2 * GT.C_upper)) / 4) = δ_mv / 8 := by field_simp; ring
    linarith
  obtain ⟨δ', hδ', hNC_ev⟩ := hNC (ENNReal.ofReal (δ_mv / (2 * GT.C_upper)))
    (ENNReal.ofReal_pos.mpr (by positivity))
  letI := D.curves.points 0 (2 + S.r)
  -- Pick ρ > 0 so closedBall 0 ρ stays in ball 0 Dc.r, lands in W, stays within δ'/2 of centre,
  -- and has cylinder coords within ε/2 of (t_star, s_star)
  set t_star : AN.AngleCircle := (Dom.tree.cylinder i c x₀).1
  set s_star : ℝ := (Dom.tree.cylinder i c x₀).2
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc.r := Metric.mem_ball_self Dc.pos
  have hbr : ∀ z ∈ Metric.ball (0 : ℂ) Dc.r, (LP.qLim Dc z).1 = c := fun z hz =>
    (LP.qLim_branch_const Dc hz).trans (congrArg Prod.fst hq0)
  have hcont_tot : ContinuousAt (fun q : ℂ × LP.P.B => LP.P.total (Dc.ψ q.1 q.2)) (0, LP.b0) :=
    LP.htot.continuousAt.comp (Dc.cont.continuousAt
      ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨h0r, Dc.mem_V⟩))
  have hnear_tot : ∀ᶠ q in 𝓝 ((0 : ℂ), LP.b0),
      dist (LP.P.total (Dc.ψ q.1 q.2)) (LP.P.total (Dc.ψ 0 LP.b0)) < δ' / 2 ∧
      q.1 ∈ Metric.ball (0 : ℂ) Dc.r ∧ q.2 ∈ Dc.V := by
    refine (Metric.tendsto_nhds.1 hcont_tot (δ' / 2) (by positivity)).and ?_
    exact (Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨h0r, Dc.mem_V⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hnear_tot
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hnear_tot
  have hcont_q2 : ContinuousAt (fun z => (LP.qLim Dc z).2) 0 :=
    (continuous_snd.comp_continuousOn (LP.qLim_contOn Dc)).continuousAt
      (Metric.isOpen_ball.mem_nhds h0r)
  have hq2_0 : (LP.qLim Dc 0).2 = x₀ := congrArg Prod.snd hq0
  have hcont_cyl : ContinuousAt (fun z => Dom.tree.cylinder i c (LP.qLim Dc z).2) 0 := by
    have hc1 : ContinuousAt (Dom.tree.cylinder i c) (LP.qLim Dc 0).2 := by
      rw [hq2_0]
      exact (continuousOn_cylinder Dom.tree i c hc).continuousAt
        ((isOpen_cylinderDomain Dom.tree i c).mem_nhds (hW_sub hx₀W))
    exact hc1.comp (f := fun z => (LP.qLim Dc z).2) hcont_q2
  have hnear_z : ∀ᶠ z in 𝓝 (0 : ℂ),
      pa z ∧ (LP.qLim Dc z).2 ∈ W ∧
      dist (Dom.tree.cylinder i c (LP.qLim Dc z).2).1 t_star < ε / 2 ∧
      |(Dom.tree.cylinder i c (LP.qLim Dc z).2).2 - s_star| < ε / 2 := by
    have hW_mem : W ∈ 𝓝 (LP.qLim Dc 0).2 := by rw [hq2_0]; exact hW.mem_nhds hx₀W
    refine hpa.and ((hcont_q2.eventually hW_mem).and ?_)
    have ht : Tendsto (fun z => (Dom.tree.cylinder i c (LP.qLim Dc z).2).1) (𝓝 0) (𝓝 t_star) := by
      have h1 := (continuous_fst.continuousAt.comp hcont_cyl).tendsto
      simpa only [Function.comp_apply, hq2_0, t_star] using h1
    have hs : Tendsto (fun z => (Dom.tree.cylinder i c (LP.qLim Dc z).2).2) (𝓝 0) (𝓝 s_star) := by
      have h1 := (continuous_snd.continuousAt.comp hcont_cyl).tendsto
      simpa only [Function.comp_apply, hq2_0, s_star] using h1
    have habs : Tendsto (fun z => |(Dom.tree.cylinder i c (LP.qLim Dc z).2).2 - s_star|) (𝓝 0) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hs.sub_const s_star).abs
    exact (Metric.tendsto_nhds.1 ht (ε / 2) (by positivity)).and
      (habs.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨ρ, hρ, hρball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear_z
  set r₀ : ℝ := ρ / 2 with hr₀_def
  have hr₀ : 0 < r₀ := by positivity
  have hρ_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) Dc.r := fun z hz =>
    (hpab (hρball hz).1 hpb.self_of_nhds).2.1
  have hρ_punc : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, LP.qLim Dc z ∈ Dom.tree.puncturedNorm i := by
    intro z hz
    have h1 := (Dom.tree.mem_cylinderDomain_iff i c hc (LP.qLim Dc z).2).mp (hW_sub (hρball hz).2.1)
    rwa [← hbr z (hρ_sub hz)] at h1
  -- Uniform validity, piece matching, and cylinder convergence on closedBall 0 ρ
  have hcyl_ev := (LS.φ_mono.tendsto_atTop).eventually
    (LP.eventually_piece_and_cyl_on_compact Dc (isCompact_closedBall 0 ρ) hρ_sub hρ_punc
      (ε := min (1 / 4) (ε / 2)) (lt_min (by norm_num) (by positivity)))
  have hpb_ev : ∀ᶠ k in atTop, pb (LP.b (LS.φ k)) :=
    (LP.b_tendsto.comp LS.φ_mono.tendsto_atTop).eventually hpb
  have hNC_ev' : ∀ᶠ k in atTop, ∀ z_u : DM.PointedClasses 0 (2 + S.r),
      floerActivityOn σ (LP.rep (LS.φ k)).toData
        {q | dist ((S.L (LP.sub (LS.φ k))).point q) z_u < δ'} ≤
          ENNReal.ofReal (δ_mv / (2 * GT.C_upper)) :=
    (LP.sub_mono.comp LS.φ_mono).tendsto_atTop.eventually hNC_ev
  have hgood : ∀ᶠ k in atTop, LP.b (LS.φ k) ∈ Dc.V ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) ρ, (LP.qSeq Dc (LS.φ k) z).2 ∈
        AN.cylinderDomain (LP.rep (LS.φ k)).tree.main (LP.rep (LS.φ k)).tree.negEnd
          (LP.rep (LS.φ k)).tree.posEnd
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1) (LP.qSeq Dc (LS.φ k) z).1) ∧
      GW.HolomorphicOn GT.J_big (LS.discSeq Dc k) (Metric.ball (0 : ℂ) ρ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        GW.energyDensity GT.J_big (LS.discSeq Dc k) z ≤ C_mv * δ_mv / r₀ ^ 2 := by
    filter_upwards [hcyl_ev, hpb_ev, hNC_ev'] with k hck hpbk hnk
    have hbV : LP.b (LS.φ k) ∈ Dc.V := hck.1
    have hdom_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, _ := fun z hz => (hck.2 z hz).1
    have hpiece0 : (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) 0).1 =
        Dom.pieceIdx (LP.ρ (LS.φ k)) i := (hck.2 0 (Metric.mem_closedBall_self hρ.le)).2.1
    have hshift : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
        |((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
          (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
          (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1 := by
      intro z hz
      have hzcb := Metric.ball_subset_closedBall hz
      have h1 := (hck.2 z hzcb).2.2.2
      have h1' : |(((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
          (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - Dom.sShift (LP.ρ (LS.φ k)) i) -
          (Dom.tree.cylinder i c (LP.qLim Dc z).2).2| < 1 / 4 := by
        rw [hbr z (hρ_sub hzcb)] at h1; exact lt_of_lt_of_le h1 (min_le_left _ _)
      have h2 := hW_s (LP.qLim Dc z).2 (hρball hzcb).2.1
      have htri := abs_sub_le
        (((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
          (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - Dom.sShift (LP.ρ (LS.φ k)) i)
        (Dom.tree.cylinder i c (LP.qLim Dc z).2).2 s₀
      have hsub_eq : ((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
          (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
          (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i) =
          (((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq Dc (LS.φ k) z).1)
          (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - Dom.sShift (LP.ρ (LS.φ k)) i) - s₀ := by ring
      rw [hsub_eq]; linarith
    obtain ⟨hhol, hup⟩ := LS.hol_and_energy_on_open Dc hbV Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hρ_sub) (fun z hz => hdom_cb z (Metric.ball_subset_closedBall hz))
      hpiece0 hshift
    have hE_ball : GW.localEnergy GT.J_big (LS.discSeq Dc k) (Metric.ball (0 : ℂ) ρ) ≤
        ENNReal.ofReal δ_mv := by
      have hbox : (LP.qSeq Dc (LS.φ k) 0).1 = (LP.rep (LS.φ k)).tree.main (Dom.pieceIdx (LP.ρ (LS.φ k)) i) →
          ∀ z ∈ Metric.ball (0 : ℂ) ρ,
            dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).1 t_star < ε ∧
            |((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
              (s_star + Dom.sShift (LP.ρ (LS.φ k)) i)| < ε := by
        intro _ z hz
        have hzcb := Metric.ball_subset_closedBall hz
        have hpc := (hck.2 z hzcb).2.1
        have hdt1 : dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).1
            (Dom.tree.cylinder i c (LP.qLim Dc z).2).1 < ε / 2 := by
          have ht0 := (hck.2 z hzcb).2.2.1
          rw [hpc, hbr z (hρ_sub hzcb)] at ht0
          exact lt_of_lt_of_le ht0 (min_le_right _ _)
        have hds1 : |(((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - Dom.sShift (LP.ρ (LS.φ k)) i) -
            (Dom.tree.cylinder i c (LP.qLim Dc z).2).2| < ε / 2 := by
          have hs0 := (hck.2 z hzcb).2.2.2
          rw [hpc, hbr z (hρ_sub hzcb)] at hs0
          exact lt_of_lt_of_le hs0 (min_le_right _ _)
        refine ⟨?_, ?_⟩
        · linarith [dist_triangle ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).1
            (Dom.tree.cylinder i c (LP.qLim Dc z).2).1 t_star, (hρball hzcb).2.2.1]
        · have htri := abs_sub_le
            (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 - Dom.sShift (LP.ρ (LS.φ k)) i)
            (Dom.tree.cylinder i c (LP.qLim Dc z).2).2 s_star
          have heq : ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
              (s_star + Dom.sShift (LP.ρ (LS.φ k)) i) =
              (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq Dc (LS.φ k) z).1 (LP.qSeq Dc (LS.φ k) z).2).2 -
              Dom.sShift (LP.ρ (LS.φ k)) i) - s_star := by ring
          rw [heq]; linarith [(hρball hzcb).2.2.2]
      have h1 := hup t_star (s_star + Dom.sShift (LP.ρ (LS.φ k)) i) ε hε_pos hε_lt hbox
      have himg_sub : LP.qSeq Dc (LS.φ k) '' Metric.ball (0 : ℂ) ρ ⊆
          {q | dist ((S.L (LP.sub (LS.φ k))).point q) (LP.P.total (Dc.ψ 0 (LP.b (LS.φ k)))) < δ'} := by
        rintro _ ⟨z, hz, rfl⟩
        have hzcb := Metric.ball_subset_closedBall hz
        show dist ((S.L (LP.sub (LS.φ k))).point (LP.qSeq Dc (LS.φ k) z)) _ < δ'
        rw [LP.point_qSeq Dc hbV (hρ_sub hzcb)]
        have e1 := (hpab (hρball hzcb).1 hpbk).1
        have e2 := (hpab (hρball (Metric.mem_closedBall_self hρ.le)).1 hpbk).1
        linarith [dist_triangle_right (LP.P.total (Dc.ψ z (LP.b (LS.φ k))))
          (LP.P.total (Dc.ψ 0 (LP.b (LS.φ k)))) (LP.P.total (Dc.ψ 0 LP.b0))]
      have h2 : floerEnergyOn σ (LP.rep (LS.φ k)).toData (LP.qSeq Dc (LS.φ k) '' Metric.ball (0 : ℂ) ρ) ≤
          ENNReal.ofReal (δ_mv / (2 * GT.C_upper)) :=
        le_trans (floerEnergyOn_mono _ himg_sub)
          (le_trans (floerEnergyOn_le_activity _ _) (hnk _))
      have h3 : ENNReal.ofReal GT.C_upper *
          (ENNReal.ofReal (δ_mv / (2 * GT.C_upper)) + ENNReal.ofReal ((2 * ε) ^ 2)) ≤
          ENNReal.ofReal δ_mv := by
        rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
          ← ENNReal.ofReal_mul hCu.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul : GT.C_upper * (δ_mv / (2 * GT.C_upper)) = δ_mv / 2 := by
          have hCu_ne : GT.C_upper ≠ 0 := hCu.ne'
          field_simp; ring
        nlinarith
      exact le_trans h1 (le_trans (mul_le_mul_left' (add_le_add_right h2 _) _) h3)
    refine ⟨hbV, hdom_cb, hhol, fun z hz => ?_⟩
    have hsub : Metric.ball z r₀ ⊆ Metric.ball (0 : ℂ) ρ := by
      intro y hy
      rw [Metric.mem_ball] at hy hz ⊢
      linarith [dist_triangle y z 0, hr₀_def]
    have hEz : GW.localEnergy GT.J_big (LS.discSeq Dc k) (Metric.ball z r₀) ≤ ENNReal.ofReal δ_mv :=
      le_trans (lintegral_mono_set hsub) hE_ball
    have hmvz := hmv (LS.discSeq Dc k) z r₀ hr₀
      ⟨hhol.1.mono hsub, fun w hw => hhol.2 w (hsub hw)⟩ hEz
    have htoReal : (GW.localEnergy GT.J_big (LS.discSeq Dc k) (Metric.ball z r₀)).toReal ≤ δ_mv :=
      ENNReal.toReal_le_of_le_ofReal hδ_mv.le hEz
    exact le_trans hmvz (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htoReal hC_mv.le) (sq_nonneg _))
  -- Extract holomorphic limit & energy convergence on every subsequence
  have hsubseq : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ v : ℂ → GT.X_big, GW.HolomorphicOn GT.J_big v (Metric.ball (0 : ℂ) r₀) ∧
        EqOn (LS.discLim Dc) v (Metric.ball (0 : ℂ) r₀) ∧
        ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) r₀ →
          Tendsto (fun k => GW.localEnergy GT.J_big (LS.discSeq Dc (ns (τ k))) Q) atTop
            (𝓝 (GW.localEnergy GT.J_big v Q)) := by
    intro ns hns
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hns.eventually hgood)
    have hK' : ∀ k, _ := fun k => hK (k + K) (Nat.le_add_left K k)
    have hr₀ρ : Metric.ball (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) ρ :=
      Metric.ball_subset_ball (by linarith [hr₀_def])
    obtain ⟨τ, v, hτ, hv, huni, hen⟩ := hJ.compactness (Metric.ball (0 : ℂ) r₀) Metric.isOpen_ball
      (fun k => LS.discSeq Dc (ns (k + K))) (C_mv * δ_mv / r₀ ^ 2)
      (fun k => ⟨(hK' k).2.2.1.1.mono hr₀ρ, fun w hw => (hK' k).2.2.1.2 w (hr₀ρ hw)⟩)
      (fun k => (hK' k).2.2.2)
    refine ⟨fun k => τ k + K, fun a b h => Nat.add_lt_add_right (hτ h) K, v, hv, fun z hz => ?_, hen⟩
    have hzcb : z ∈ Metric.closedBall (0 : ℂ) ρ := Metric.ball_subset_closedBall (hr₀ρ hz)
    have hpt : Tendsto (fun k => LS.discSeq Dc (ns (τ k + K)) z) atTop (𝓝 (LS.discLim Dc z)) :=
      LS.tendsto_discSeq Dc (z := fun _ => z) tendsto_const_nhds (hρ_sub hzcb)
        (congrArg Prod.fst hq0) (hρ_punc z hzcb)
        (hns.comp ((tendsto_add_atTop_nat K).comp hτ.tendsto_atTop))
        (fun k => (hK' (τ k)).2.1 z hzcb)
    refine eq_of_tendsto_diagonal hpt fun N hN hdN => ?_
    filter_upwards [huni {z} isCompact_singleton (singleton_subset_iff.2 hz) N hN hdN] with k hk
    exact hk z rfl
  refine ⟨r₀, hr₀, (Metric.closedBall_subset_closedBall (by linarith [hr₀_def])).trans hρ_sub,
    fun z hz => (hρball (Metric.closedBall_subset_closedBall (by linarith [hr₀_def]) hz)).2.1, ?_, fun Q hQ hQr => ?_⟩
  · obtain ⟨-, -, v, hv, heq, -⟩ := hsubseq id tendsto_id
    exact holomorphicOn_congr GT.J_big hv Metric.isOpen_ball heq
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨τ, -, v, -, heq, hen⟩ := hsubseq ns hns
    refine ⟨τ, ?_⟩
    rw [localEnergy_congr GT.J_big Metric.isOpen_ball heq hQ.isClosed.measurableSet hQr]
    exact hen Q hQ hQr

/-- Every non-nodal point of `W` satisfies `CRAt GT.J_big LS.lift`. -/
theorem crAt_of_nonNodal (hNC : S.NoConcentration) (hc : Dom.tree.pieceOf c = i)
    {W : Set AN.RiemannSphere} (hW : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
    (hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2)
    {x₀ : AN.RiemannSphere} (hx₀W : x₀ ∈ W)
    (hnb : LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, x₀)) ∉
      (LP.P.obj LP.b0).val.curve.branchPoints) :
    CRAt GT.J_big LS.lift x₀ := by
  let p₀ := LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, x₀))
  obtain ⟨Dc, -, hlam0⟩ := exists_discChart LP.P LP.hhol LP.b0 p₀ hnb univ isOpen_univ (mem_univ _)
  have hq0 : LP.qLim Dc 0 = (c, x₀) := by
    unfold LimPatch.qLim
    rw [hlam0, Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  obtain ⟨r₀, hr₀, -, -, hholo, -⟩ := LS.disc_holomorphic hNC hc hW hW_sub hW_s Dc hx₀W hq0
  let emb : AN.RiemannSphere → (LP.P.obj LP.b0).val.curve.N :=
    fun y => LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, y))
  have hemb_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω emb :=
    LP.e0.lift.symm.contMDiff.comp (Dom.L_lim.presentation.inverseHolomorphic c)
  have hpt0 : pt LP.P LP.b0 p₀ = Dc.ψ 0 LP.b0 := by
    rw [← Dc.pt_lam LP.b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos), hlam0]
  have hpW : pt LP.P LP.b0 p₀ ∈ Dc.W := hpt0 ▸ Dc.mem_W LP.b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos)
  have hWo : IsOpen (pt LP.P LP.b0 ⁻¹' Dc.W) := Dc.isOpen_W.preimage (continuous_pt LP.P LP.b0)
  let χ : AN.RiemannSphere → ℂ := (fun w => Dc.φ (pt LP.P LP.b0 w)) ∘ emb
  have hχ_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ x₀ :=
    ((Dc.hol_inv LP.b0 Dc.mem_V).contMDiffAt (hWo.mem_nhds hpW)).comp x₀ (hemb_hol x₀)
  have hχ0 : χ x₀ = 0 := by
    change Dc.φ (pt LP.P LP.b0 p₀) = 0
    rw [hpt0, Dc.φ_ψ LP.b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos)]
  refine crAt_comp GT.J_big Metric.isOpen_ball hholo hχ_hol (hχ0 ▸ Metric.mem_ball_self hr₀) ?_
  have hnhds : emb ⁻¹' (pt LP.P LP.b0 ⁻¹' Dc.W) ∈ 𝓝 x₀ :=
    (hWo.preimage hemb_hol.continuous).mem_nhds hpW
  filter_upwards [hnhds] with y hy
  show LS.lift y = LS.lift (LP.qLim Dc (χ y)).2
  have hlamy : Dc.lam LP.b0 (χ y) = emb y := (Dc.eq_lam LP.b0 Dc.mem_V (emb y) hy).2
  have hqy : LP.qLim Dc (χ y) = (c, y) := by
    unfold LimPatch.qLim
    rw [hlamy]
    simp [emb]
  rw [hqy]

end LiftSlice

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
