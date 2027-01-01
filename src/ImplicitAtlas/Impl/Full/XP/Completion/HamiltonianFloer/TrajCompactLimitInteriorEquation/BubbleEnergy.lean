import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.SetSep
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.ComplexMeasure

/-!
# Finite Punctured-Disc Energy on Bubble Branches

Proves a uniform finite upper bound on `GW.localEnergy GT.J_big (LS.lift ∘ (chartAt ℂ x₀).symm) K`
for every compact subset `K` of a punctured disc around a bubble node `x₀` on a bubble branch
`c ≠ Dom.tree.main i`. Because `Dom.tree.cylinder i c` is constant on bubble branches, the `T²`-area
defect `(2 * ε)^2` in `GT.holomorphic_and_energy` can be chosen arbitrarily small across any finite
cover.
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
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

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

/-- Uniform compact energy bound in a chart on a bubble branch `c ≠ Dom.tree.main i`. -/
theorem localEnergy_bubble_compact_le (hE : FloerEnergyFacts σ γm γp) (hNC : S.NoConcentration)
    (hc : Dom.tree.pieceOf c = i) (hbub : c ≠ Dom.tree.main i)
    {W : Set AN.RiemannSphere} (hW : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
    (hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2)
    (x₀ : AN.RiemannSphere) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ (chartAt ℂ x₀).target)
    (hKW : ∀ y ∈ K, (chartAt ℂ x₀).symm y ∈ W)
    (hKnb : ∀ y ∈ K, LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, (chartAt ℂ x₀).symm y)) ∉
      (LP.P.obj LP.b0).val.curve.branchPoints) :
    GW.localEnergy GT.J_big (LS.lift ∘ (chartAt ℂ x₀).symm) K ≤
      ENNReal.ofReal GT.C_upper * ((hE.energyBound.choose : ℝ≥0∞) + 1) := by
  classical
  set ch := chartAt ℂ x₀
  set h : ℂ → GT.X_big := LS.lift ∘ ch.symm
  set Emax : ℝ≥0 := hE.energyBound.choose
  have hEmax : ∀ (k' : ℕ) (a : FloerTrajectory σ γm γp k'), floerTotalEnergy σ a.toData ≤ Emax :=
    hE.energyBound.choose_spec
  set Ctot : ℝ≥0∞ := ENNReal.ofReal GT.C_upper * ((Emax : ℝ≥0∞) + 1)
  have hCtot : Ctot ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)
  let emb : AN.RiemannSphere → (LP.P.obj LP.b0).val.curve.N :=
    fun y => LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, y))
  have hemb_cont : Continuous emb :=
    LP.e0.lift.symm.continuous.comp (Dom.L_lim.presentation.normal.symm.continuous.comp
      (continuous_const.prod_mk continuous_id))
  have hnonbranch_open : IsOpen (W ∩ emb ⁻¹' (LP.P.obj LP.b0).val.curve.branchPointsᶜ) :=
    hW.inter ((isOpen_nonBranch (LP.P.obj LP.b0).val.curve).preimage hemb_cont)
  have hex : ∀ y ∈ K, ∃ (Dc : DiscChart LP.P LP.b0) (r₀ : ℝ), 0 < r₀ ∧
      Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, (LP.qLim Dc z).2 ∈ W) ∧
      (∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) r₀ →
        Tendsto (fun k => GW.localEnergy GT.J_big (LS.discSeq Dc k) Q) atTop
          (𝓝 (GW.localEnergy GT.J_big (LS.discLim Dc) Q))) ∧
      LP.qLim Dc 0 = (c, ch.symm y) := by
    intro y hy
    obtain ⟨Dc, -, hlam⟩ := exists_discChart LP.P LP.hhol LP.b0 (emb (ch.symm y))
      (hKnb y hy) univ isOpen_univ (mem_univ _)
    have hq0 : LP.qLim Dc 0 = (c, ch.symm y) := by
      unfold LimPatch.qLim; rw [hlam]; simp [emb]
    obtain ⟨r₀, hr₀, hsub, hWcb, -, hen⟩ := LS.disc_holomorphic hNC hc hW hW_sub hW_s Dc (hKW y hy) hq0
    exact ⟨Dc, r₀, hr₀, hsub, hWcb, hen, hq0⟩
  by_cases hKempty : K = ∅
  · subst hKempty; simp [GW.localEnergy]
  have hKne : K.Nonempty := nonempty_iff_ne_empty.2 hKempty
  haveI : Nonempty (DiscChart LP.P LP.b0) := by
    obtain ⟨y, hy⟩ := hKne
    obtain ⟨Dc, -⟩ := hex y hy
    exact ⟨Dc⟩
  choose! Dc r₀ hr₀ hsub hWcb hen hq0 using hex
  let χ : ℂ → AN.RiemannSphere → ℂ := fun y z => (Dc y).φ (pt LP.P LP.b0 (emb z))
  let O : ℂ → Set AN.RiemannSphere := fun y =>
    emb ⁻¹' (pt LP.P LP.b0 ⁻¹' (Dc y).W) ∩ χ y ⁻¹' Metric.ball (0 : ℂ) (r₀ y / 2)
  have hWo : ∀ y, IsOpen (emb ⁻¹' (pt LP.P LP.b0 ⁻¹' (Dc y).W)) := fun y =>
    ((Dc y).isOpen_W.preimage (continuous_pt LP.P LP.b0)).preimage hemb_cont
  have hχc : ∀ y, ContinuousOn (χ y) (emb ⁻¹' (pt LP.P LP.b0 ⁻¹' (Dc y).W)) := fun y =>
    ((Dc y).hol_inv LP.b0 (Dc y).mem_V).continuousOn.comp hemb_cont.continuousOn fun _ hz => hz
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    (hχc y).isOpen_inter_preimage (hWo y) Metric.isOpen_ball
  let Ω : ℂ → Set ℂ := fun y => ch.target ∩ ch.symm ⁻¹' (W ∩ O y)
  have hΩo : ∀ y, IsOpen (Ω y) := fun y =>
    ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (hW.inter (hOo y))
  have hself : ∀ y ∈ K, y ∈ Ω y := by
    intro y hy
    have hlam0 : (Dc y).lam LP.b0 0 = emb (ch.symm y) := by
      have h1 := hq0 y hy
      unfold LimPatch.qLim at h1
      have h2 := congrArg (LP.e0.lift.symm ∘ Dom.L_lim.presentation.normal.symm) h1
      simpa [emb] using h2
    have hpt : pt LP.P LP.b0 (emb (ch.symm y)) = (Dc y).ψ 0 LP.b0 := by
      rw [← (Dc y).pt_lam LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos), hlam0]
    refine ⟨hKt hy, hKW y hy, ?_, ?_⟩
    · show pt LP.P LP.b0 (emb (ch.symm y)) ∈ (Dc y).W
      rw [hpt]; exact (Dc y).mem_W LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos)
    · show (Dc y).φ (pt LP.P LP.b0 (emb (ch.symm y))) ∈ Metric.ball (0 : ℂ) (r₀ y / 2)
      rw [hpt, (Dc y).φ_ψ LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos)]
      exact Metric.mem_ball_self (half_pos (hr₀ y hy))
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover Ω (fun y hy => (hΩo y).mem_nhds (hself y hy))
  -- Helper: change of variables from a compact F ⊆ Ω y to Q := (χ y ∘ ch.symm) '' F
  have hchange : ∀ y ∈ t, ∀ F : Set ℂ, IsCompact F → F ⊆ Ω y →
      ∃ Q : Set ℂ, IsCompact Q ∧ Q ⊆ Metric.ball (0 : ℂ) (r₀ y / 2) ∧
        (Dc y).lam LP.b0 '' Q = emb '' (ch.symm '' F) ∧
        GW.localEnergy GT.J_big h F = GW.localEnergy GT.J_big (LS.discLim (Dc y)) Q := by
    intro y hy F hF hFΩ
    have hyK := htK y hy
    let τ : ℂ → ℂ := fun w => χ y (ch.symm w)
    have hτc : ContinuousOn τ F :=
      (hχc y).comp (ch.continuousOn_symm.mono fun w hw => (hFΩ hw).1) fun w hw => (hFΩ hw).2.2.1
    have hlamτ : ∀ w ∈ F, (Dc y).lam LP.b0 (τ w) = emb (ch.symm w) := fun w hw =>
      ((Dc y).eq_lam LP.b0 (Dc y).mem_V _ (hFΩ hw).2.2.1).2
    have hqτ : ∀ w ∈ F, (LP.qLim (Dc y) (τ w)).2 = ch.symm w := fun w hw => by
      unfold LimPatch.qLim; rw [hlamτ w hw]; simp [emb]
    have hQsub : τ '' F ⊆ Metric.ball (0 : ℂ) (r₀ y / 2) := by
      rintro _ ⟨w, hw, rfl⟩; exact (hFΩ hw).2.2.2
    have himg1 : (Dc y).lam LP.b0 '' (τ '' F) = emb '' (ch.symm '' F) := by
      rw [image_image, image_image]; exact image_congr hlamτ
    have hball_sub : Metric.ball (0 : ℂ) (r₀ y) ⊆ Metric.ball (0 : ℂ) (Dc y).r :=
      Metric.ball_subset_closedBall.trans (hsub y hyK)
    have hrsub : τ '' F ⊆ Metric.ball (0 : ℂ) (r₀ y) :=
      hQsub.trans (Metric.ball_subset_ball (by linarith [hr₀ y hyK]))
    have hq2_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (LP.qLim (Dc y) z).2)
        (Metric.ball (0 : ℂ) (r₀ y)) := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => LP.e0.lift ((Dc y).lam LP.b0 z))
          (Metric.ball (0 : ℂ) (r₀ y)) :=
        LP.e0.lift.contMDiff.comp_contMDiffOn (((Dc y).hol_lam LP.b0 (Dc y).mem_V).mono hball_sub)
      exact (Dom.L_lim.presentation.forwardHolomorphic c).comp h1 fun z hz =>
        (LP.qLim_branch_const (Dc y) (hball_sub hz)).trans (congrArg Prod.fst (hq0 y hyK))
    have hq2_inj : InjOn (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y)) := by
      intro z₁ hz₁ z₂ hz₂ hz
      have h1 : (LP.qLim (Dc y) z₁).1 = (LP.qLim (Dc y) z₂).1 :=
        (LP.qLim_branch_const (Dc y) (hball_sub hz₁)).trans
          (LP.qLim_branch_const (Dc y) (hball_sub hz₂)).symm
      exact (Dc y).injOn_lam (Dc y).mem_V (hball_sub hz₁) (hball_sub hz₂)
        (LP.e0.lift.injective (Dom.L_lim.presentation.normal.injective (Prod.ext h1 hz)))
    have hq2_maps : MapsTo (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y))
        (W ∩ emb ⁻¹' (LP.P.obj LP.b0).val.curve.branchPointsᶜ) := by
      intro z hz
      refine ⟨hWcb y hyK z (Metric.ball_subset_closedBall hz), ?_⟩
      have hbr : (LP.qLim (Dc y) z).1 = c :=
        (LP.qLim_branch_const (Dc y) (hball_sub hz)).trans (congrArg Prod.fst (hq0 y hyK))
      have hemb_eq : emb (LP.qLim (Dc y) z).2 = (Dc y).lam LP.b0 z := by
        simp only [emb]; rw [← hbr]; simp [LimPatch.qLim]
      rw [mem_preimage, hemb_eq]
      exact (Dc y).not_branch (Dc y).mem_V (hball_sub hz)
    have himg2 : (fun z => ch (LP.qLim (Dc y) z).2) '' (τ '' F) = F := by
      rw [image_image]
      refine (image_congr fun w hw => ?_).trans (image_id F)
      show ch (LP.qLim (Dc y) (τ w)).2 = w
      rw [hqτ w hw, ch.right_inv (hFΩ hw).1]
    refine ⟨τ '' F, hF.image_of_continuousOn hτc, hQsub, himg1, ?_⟩
    have hch := localEnergy_chart_open GT.J_big (g := LS.lift) hnonbranch_open
      (fun z hz => LS.crAt_of_nonNodal hNC hc hW hW_sub hW_s hz.1 hz.2)
      Metric.isOpen_ball hq2_hol hq2_inj hq2_maps x₀
      (Q := τ '' F) (hF.image_of_continuousOn hτc).isClosed.measurableSet (fun z hz => by
        refine ⟨hrsub hz, ?_⟩
        obtain ⟨w, hw, rfl⟩ := hz
        show (LP.qLim (Dc y) (τ w)).2 ∈ ch.source
        rw [hqτ w hw]
        exact ch.map_target (hFΩ hw).1)
    rw [himg2] at hch
    exact hch
  -- Energy on any pairwise disjoint family of compacts F y ⊆ Ω y is bounded by Ctot
  have hFsum_bound : ∀ (F : ℂ → Set ℂ), (∀ y ∈ t, IsCompact (F y)) → (∀ y ∈ t, F y ⊆ Ω y) →
      (∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → Disjoint (F y) (F y')) →
      ∑ y ∈ t, GW.localEnergy GT.J_big h (F y) ≤ Ctot := by
    intro F hFc hFΩ hFdisj
    obtain ⟨U_F, K_F, hUo, hKc, hFU, hUK, hKΩ, hKdisj⟩ :=
      exists_disjoint_open_compact_nhds t F Ω hFc (fun y _ => hΩo y) hFΩ hFdisj
    have hQex : ∀ y ∈ t, ∃ Q : Set ℂ, IsCompact Q ∧ Q ⊆ Metric.ball (0 : ℂ) (r₀ y / 2) ∧
        (Dc y).lam LP.b0 '' Q = emb '' (ch.symm '' F y) ∧
        GW.localEnergy GT.J_big h (F y) = GW.localEnergy GT.J_big (LS.discLim (Dc y)) Q :=
      fun y hy => hchange y hy (F y) (hFc y hy) (hFΩ y hy)
    choose! Q hQc hQs hQi hQe using hQex
    rw [Finset.sum_congr rfl hQe]
    have hlim : Tendsto (fun k => ∑ y ∈ t, GW.localEnergy GT.J_big (LS.discSeq (Dc y) k) (Q y))
        atTop (𝓝 (∑ y ∈ t, GW.localEnergy GT.J_big (LS.discLim (Dc y)) (Q y))) :=
      tendsto_finset_sum _ fun y hy => hen y (htK y hy) (Q y) (hQc y hy)
        ((hQs y hy).trans (Metric.ball_subset_ball (by linarith [hr₀ y (htK y hy)])))
    refine le_of_tendsto hlim ?_
    -- Pull U_F y and K_F y to Dc y
    let U : ℂ → Set ℂ := fun y =>
      Metric.ball (0 : ℂ) (r₀ y / 2) ∩
        (fun z => (LP.qLim (Dc y) z).2) ⁻¹' (ch.source ∩ ch ⁻¹' U_F y)
    let KU : ℂ → Set ℂ := fun y => (fun w => χ y (ch.symm w)) '' K_F y
    have hU_open : ∀ y ∈ t, IsOpen (U y) := fun y hy => by
      have hopen_tgt : IsOpen (ch.source ∩ ch ⁻¹' U_F y) :=
        ch.continuousOn.isOpen_inter_preimage ch.open_source (hUo y hy)
      have hq2c : ContinuousOn (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y / 2)) :=
        (continuous_snd.comp_continuousOn (LP.qLim_contOn (Dc y))).mono
          ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
            (by linarith [hr₀ y (htK y hy)]))).trans (hsub y (htK y hy)))
      exact hq2c.isOpen_inter_preimage Metric.isOpen_ball hopen_tgt
    have hKU_comp : ∀ y ∈ t, IsCompact (KU y) := fun y hy =>
      (hKc y hy).image_of_continuousOn
        ((hχc y).comp (ch.continuousOn_symm.mono fun w hw => (hKΩ y hy hw).1)
          fun w hw => (hKΩ y hy hw).2.2.1)
    have hKU_sub : ∀ y ∈ t, KU y ⊆ Metric.ball (0 : ℂ) (r₀ y / 2) := fun y hy => by
      rintro _ ⟨w, hw, rfl⟩; exact (hKΩ y hy hw).2.2.2
    have hKU_r : ∀ y ∈ t, KU y ⊆ Metric.ball (0 : ℂ) (Dc y).r := fun y hy =>
      (hKU_sub y hy).trans ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hr₀ y (htK y hy)]))).trans
          (hsub y (htK y hy)))
    have hQU : ∀ y ∈ t, Q y ⊆ U y := fun y hy z hz => by
      refine ⟨hQs y hy hz, ?_⟩
      have h1 : (Dc y).lam LP.b0 z ∈ emb '' (ch.symm '' F y) := hQi y hy ▸ mem_image_of_mem _ hz
      obtain ⟨_, ⟨w, hwF, rfl⟩, hlam_eq⟩ := h1
      have hq2 : (LP.qLim (Dc y) z).2 = ch.symm w := by
        unfold LimPatch.qLim; rw [← hlam_eq]; simp [emb]
      show (LP.qLim (Dc y) z).2 ∈ ch.source ∧ ch (LP.qLim (Dc y) z).2 ∈ U_F y
      rw [hq2]
      exact ⟨ch.map_target (hFΩ y hy hwF).1, by rw [ch.right_inv (hFΩ y hy hwF).1]; exact hFU y hy hwF⟩
    have hUKU : ∀ y ∈ t, U y ⊆ KU y := fun y hy z hz => by
      have hz_r : z ∈ Metric.ball (0 : ℂ) (Dc y).r :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
          (by linarith [hr₀ y (htK y hy)]))).trans (hsub y (htK y hy)) hz.1
      set w := ch (LP.qLim (Dc y) z).2
      have hwK : w ∈ K_F y := hUK y hy hz.2.2
      refine ⟨w, hwK, ?_⟩
      have hsymm : ch.symm w = (LP.qLim (Dc y) z).2 := ch.left_inv hz.2.1
      have hbr : (LP.qLim (Dc y) z).1 = c :=
        (LP.qLim_branch_const (Dc y) hz_r).trans (congrArg Prod.fst (hq0 y (htK y hy)))
      have hemb_eq : emb (ch.symm w) = (Dc y).lam LP.b0 z := by
        rw [hsymm]; simp only [emb]; rw [← hbr]; simp [LimPatch.qLim]
      change (Dc y).φ (pt LP.P LP.b0 (emb (ch.symm w))) = z
      rw [hemb_eq, (Dc y).pt_lam LP.b0 (Dc y).mem_V z hz_r, (Dc y).φ_ψ LP.b0 (Dc y).mem_V z hz_r]
    -- Choose ε_b so t.card * (2 * ε_b)^2 ≤ 1
    let ε_b : ℝ := min (1 / 4) (1 / (2 * ((t.card : ℝ) + 1)))
    have hε_pos : 0 < ε_b := lt_min (by norm_num) (by positivity)
    have hε_lt : ε_b < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set t_star := (Dom.tree.cylinder i c default).1
    set s_star := (Dom.tree.cylinder i c default).2
    have hconst_cyl : ∀ x', Dom.tree.cylinder i c x' = (t_star, s_star) := fun x' =>
      bubble_coord Dom.tree i c hc hbub x' default
    have hcyl_all : ∀ᶠ k in atTop, ∀ y ∈ t, LP.b (LS.φ k) ∈ (Dc y).V ∧ ∀ z ∈ KU y,
        (LP.qSeq (Dc y) (LS.φ k) z).2 ∈ AN.cylinderDomain (LP.rep (LS.φ k)).tree.main
          (LP.rep (LS.φ k)).tree.negEnd (LP.rep (LS.φ k)).tree.posEnd
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
          (LP.qSeq (Dc y) (LS.φ k) z).1 ∧
        (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1 =
          Dom.pieceIdx (LP.ρ (LS.φ k)) i ∧
        dist ((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
          (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).1
          (Dom.tree.cylinder i (LP.qLim (Dc y) z).1 (LP.qLim (Dc y) z).2).1 < min (1 / 4) ε_b ∧
        |(((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
          (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
          Dom.sShift (LP.ρ (LS.φ k)) i) -
          (Dom.tree.cylinder i (LP.qLim (Dc y) z).1 (LP.qLim (Dc y) z).2).2| < min (1 / 4) ε_b := by
      rw [eventually_all_finset]
      intro y hy
      have hKp : ∀ z ∈ KU y, LP.qLim (Dc y) z ∈ Dom.tree.puncturedNorm i := fun z hz => by
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (hKU_r y hy hz)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have hWmem : (LP.qLim (Dc y) z).2 ∈ W := hWcb y (htK y hy) z
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr₀ y (htK y hy)])
            (hKU_sub y hy hz)))
        have h1 := (Dom.tree.mem_cylinderDomain_iff i c hc (LP.qLim (Dc y) z).2).mp (hW_sub hWmem)
        rwa [← hbr] at h1
      exact LS.φ_mono.tendsto_atTop.eventually
        (LP.eventually_piece_and_cyl_on_compact (Dc y) (hKU_comp y hy) (hKU_r y hy) hKp
          (lt_min (by norm_num) hε_pos))
    have hdisj_all : ∀ᶠ k in atTop, ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' →
        Disjoint ((Dc y).lam (LP.b (LS.φ k)) '' KU y) ((Dc y').lam (LP.b (LS.φ k)) '' KU y') := by
      rw [eventually_all_finset]; intro y hy
      rw [eventually_all_finset]; intro y' hy'
      by_cases hne : y = y'
      · exact Eventually.of_forall fun _ h => absurd hne h
      have hd0 : Disjoint ((Dc y).lam LP.b0 '' KU y) ((Dc y').lam LP.b0 '' KU y') := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, ⟨w₁, hw₁, rfl⟩, rfl⟩ ⟨z₂, ⟨w₂, hw₂, rfl⟩, heq⟩
        have h1 := ((Dc y).eq_lam LP.b0 (Dc y).mem_V _ (hKΩ y hy hw₁).2.2.1).2
        have h2 := ((Dc y').eq_lam LP.b0 (Dc y').mem_V _ (hKΩ y' hy' hw₂).2.2.1).2
        rw [h1, h2] at heq
        have hsymm : ch.symm w₁ = ch.symm w₂ := by
          have := congrArg (Prod.snd ∘ Dom.L_lim.presentation.normal ∘ LP.e0.lift) heq
          simpa [emb] using this.symm
        have hw : w₁ = w₂ := ch.symm.injOn (hKΩ y hy hw₁).1 (hKΩ y' hy' hw₂).1 hsymm
        exact Set.disjoint_left.1 (hKdisj y hy y' hy' hne) hw₁ (hw ▸ hw₂)
      filter_upwards [eventually_disjoint_discs (Dc y) (Dc y')
        (LP.b_tendsto.comp LS.φ_mono.tendsto_atTop) (hKU_comp y hy) (hKU_comp y' hy')
        (hKU_r y hy) (hKU_r y' hy') hd0] with k hk _
      exact hk
    filter_upwards [hcyl_all, hdisj_all] with k hck hdk
    have hterm : ∀ y ∈ t, GW.localEnergy GT.J_big (LS.discSeq (Dc y) k) (Q y) ≤
        ENNReal.ofReal GT.C_upper *
          (floerEnergyOn σ (LP.rep (LS.φ k)).toData (LP.qSeq (Dc y) (LS.φ k) '' KU y) +
            ENNReal.ofReal ((2 * ε_b) ^ 2)) := by
      intro y hy
      by_cases hUempty : U y = ∅
      · have hQe' : Q y = ∅ := subset_eq_empty (hQU y hy) hUempty
        rw [hQe']; simp [GW.localEnergy]
      obtain ⟨z_ex, hz_ex⟩ := nonempty_iff_ne_empty.2 hUempty
      have hbV := (hck y hy).1
      have hpiece0 : (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) 0).1 =
          Dom.pieceIdx (LP.ρ (LS.φ k)) i := by
        have h1 := (hck y hy).2 z_ex (hUKU y hy hz_ex)
        rw [LP.qSeq_branch_const (Dc y) hbV (hKU_r y hy (hUKU y hy hz_ex))] at h1
        exact h1.2.1
      have hshift : ∀ z ∈ U y, |((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
          (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
          (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1 := by
        intro z hz
        have hzK := hUKU y hy hz
        have h1 := lt_of_lt_of_le ((hck y hy).2 z hzK).2.2.2 (min_le_left _ _)
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (hKU_r y hy hzK)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have hWmem : (LP.qLim (Dc y) z).2 ∈ W := hWcb y (htK y hy) z
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr₀ y (htK y hy)])
            (hKU_sub y hy hzK)))
        have h2 := hW_s (LP.qLim (Dc y) z).2 hWmem
        rw [hbr] at h1
        have htri := abs_sub_le
          (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i)
          (Dom.tree.cylinder i c (LP.qLim (Dc y) z).2).2 s₀
        have hsub_eq : ((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i) =
            (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i) - s₀ := by ring
        rw [hsub_eq]; linarith
      obtain ⟨-, hup⟩ := LS.hol_and_energy_on_open (Dc y) hbV (hU_open y hy)
        ((hUKU y hy).trans (hKU_r y hy))
        (fun z hz => ((hck y hy).2 z (hUKU y hy hz)).1) hpiece0 hshift
      have hbox : (LP.qSeq (Dc y) (LS.φ k) 0).1 =
          (LP.rep (LS.φ k)).tree.main (Dom.pieceIdx (LP.ρ (LS.φ k)) i) →
          ∀ z ∈ U y,
            dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).1 t_star < ε_b ∧
            |((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
              (s_star + Dom.sShift (LP.ρ (LS.φ k)) i)| < ε_b := by
        intro _ z hz
        have hzK := hUKU y hy hz
        have hinfo := (hck y hy).2 z hzK
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (hKU_r y hy hzK)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have hdt := lt_of_lt_of_le hinfo.2.2.1 (min_le_right _ _)
        have hds := lt_of_lt_of_le hinfo.2.2.2 (min_le_right _ _)
        rw [hinfo.2.1, hbr, hconst_cyl] at hdt hds
        refine ⟨hdt, ?_⟩
        have heq : ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            (s_star + Dom.sShift (LP.ρ (LS.φ k)) i) =
            (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i) - s_star := by ring
        rw [heq]; exact hds
      refine le_trans (lintegral_mono_set (hQU y hy)) ?_
      refine le_trans (hup t_star (s_star + Dom.sShift (LP.ρ (LS.φ k)) i) ε_b hε_pos hε_lt hbox) ?_
      exact mul_le_mul_left' (add_le_add_right (floerEnergyOn_mono _ (image_subset _ (hUKU y hy))) _) _
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_left' (add_le_add ?_ ?_) _
    · have hAdisj : (t : Set ℂ).PairwiseDisjoint (fun y => LP.qSeq (Dc y) (LS.φ k) '' KU y) := by
        intro y hy y' hy' hne
        show Disjoint (LP.qSeq (Dc y) (LS.φ k) '' KU y) (LP.qSeq (Dc y') (LS.φ k) '' KU y')
        have hinj : Function.Injective (fun w => (S.L (LP.sub (LS.φ k))).presentation.normal ((LP.e (LS.φ k)).lift w)) :=
          (S.L (LP.sub (LS.φ k))).presentation.normal.injective.comp (LP.e (LS.φ k)).lift.injective
        have e : ∀ y, LP.qSeq (Dc y) (LS.φ k) '' KU y =
            (fun w => (S.L (LP.sub (LS.φ k))).presentation.normal ((LP.e (LS.φ k)).lift w)) ''
              ((Dc y).lam (LP.b (LS.φ k)) '' KU y) := fun y => by
          ext q; simp only [Set.mem_image, LimPatch.qSeq]
          exact ⟨fun ⟨z, hz, hq⟩ => ⟨(Dc y).lam (LP.b (LS.φ k)) z, ⟨z, hz, rfl⟩, hq⟩,
            fun ⟨_, ⟨z, hz, rfl⟩, hq⟩ => ⟨z, hz, hq⟩⟩
        rw [e, e]
        exact (Set.disjoint_image_iff hinj).2 (hdk y hy y' hy' hne)
      haveI : T2Space (LP.rep (LS.φ k)).tree.Preimage :=
        @Prod.t2Space _ _ _ _ inferInstance AN.riemannSphereSurface.hausdorff
      have hAclosed : ∀ y ∈ t, IsClosed (LP.qSeq (Dc y) (LS.φ k) '' KU y) := fun y hy =>
        ((hKU_comp y hy).image_of_continuousOn
          ((LP.qSeq_contOn (Dc y) (hck y hy).1).mono (hKU_r y hy))).isClosed
      exact (sum_floerEnergyOn_le _ t _ hAdisj hAclosed).trans (hEmax _ _)
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans (by rw [ENNReal.ofReal_one])
      have h1 : 2 * ε_b ≤ 1 / ((t.card : ℝ) + 1) := by
        have hmin : ε_b ≤ 1 / (2 * ((t.card : ℝ) + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < (t.card : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hpos]
        rw [le_div_iff₀ (by positivity)] at hmin
        linarith
      have h2 : (2 * ε_b) ^ 2 ≤ (1 / ((t.card : ℝ) + 1)) ^ 2 := by nlinarith
      have h3 : (t.card : ℝ) * (1 / ((t.card : ℝ) + 1)) ^ 2 ≤ 1 := by
        have hpos : (0 : ℝ) < ((t.card : ℝ) + 1) ^ 2 := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one hpos]
        nlinarith [Nat.cast_nonneg (α := ℝ) t.card]
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h3
  -- Partition K into pairwise disjoint measurable pieces Ep y and inner-approximate
  let rk : ℂ → ℕ := fun y => t.toList.indexOf y
  let Ep : ℂ → Set ℂ := fun y => (K ∩ Ω y) \ ⋃ y' ∈ t.filter (fun y' => rk y' < rk y), Ω y'
  have hEm : ∀ y, MeasurableSet (Ep y) := fun y =>
    (hK.isClosed.measurableSet.inter (hΩo y).measurableSet).diff
      (Finset.measurableSet_biUnion _ fun y' _ => (hΩo y').measurableSet)
  have hEd : ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → Disjoint (Ep y) (Ep y') := by
    intro y hy y' hy' hne
    have hr : rk y ≠ rk y' := fun h =>
      hne ((List.indexOf_inj (Finset.mem_toList.2 hy) (Finset.mem_toList.2 hy')).1 h)
    have key : ∀ a b, a ∈ t → rk a < rk b → Disjoint (Ep a) (Ep b) := fun a b ha hlt =>
      Set.disjoint_left.2 fun _ hwa hwb => hwb.2 (mem_biUnion (Finset.mem_filter.2 ⟨ha, hlt⟩) hwa.1.2)
    rcases lt_or_gt_of_ne hr with hlt | hlt
    · exact key y y' hy hlt
    · exact (key y' y hy' hlt).symm
  have hcover : K ⊆ ⋃ y ∈ t, Ep y := by
    intro w hw
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (t.filter fun y => w ∈ Ω y) rk (by
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (ht hw); exact ⟨y, Finset.mem_filter.2 ⟨hy, hwy⟩⟩)
    rw [Finset.mem_filter] at hy
    refine mem_iUnion₂.2 ⟨y, hy.1, ⟨hw, hy.2⟩, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro y' hy' hwy'
    rw [Finset.mem_filter] at hy'
    have := hmin y' (Finset.mem_filter.2 ⟨hy'.1, hwy'⟩)
    omega
  have hfin : ∀ y ∈ t, GW.localEnergy GT.J_big h (Ep y) ≠ ⊤ := by
    intro y hy
    have hrpos : 0 < r₀ y := hr₀ y (htK y hy)
    have hEfin_ball : GW.localEnergy GT.J_big (LS.discLim (Dc y)) (Metric.closedBall (0 : ℂ) (r₀ y / 2)) ≤ Ctot := by
      refine le_of_tendsto (hen y (htK y hy) _ (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball (by linarith))) ?_
      have hcb_ball : Metric.closedBall (0 : ℂ) (r₀ y / 2) ⊆ Metric.ball (0 : ℂ) (3 * r₀ y / 4) :=
        Metric.closedBall_subset_ball (by linarith)
      have h34_r0 : Metric.closedBall (0 : ℂ) (3 * r₀ y / 4) ⊆ Metric.closedBall (0 : ℂ) (r₀ y) :=
        Metric.closedBall_subset_closedBall (by linarith)
      have h34_sub : Metric.closedBall (0 : ℂ) (3 * r₀ y / 4) ⊆ Metric.ball (0 : ℂ) (Dc y).r :=
        h34_r0.trans (hsub y (htK y hy))
      have hKp34 : ∀ z ∈ Metric.closedBall (0 : ℂ) (3 * r₀ y / 4), LP.qLim (Dc y) z ∈ Dom.tree.puncturedNorm i := by
        intro z hz
        have hzsub := h34_r0 hz
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (hsub y (htK y hy) hzsub)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have h1 := (Dom.tree.mem_cylinderDomain_iff i c hc (LP.qLim (Dc y) z).2).mp (hW_sub (hWcb y (htK y hy) z hzsub))
        rwa [← hbr] at h1
      filter_upwards [LS.φ_mono.tendsto_atTop.eventually
        (LP.eventually_piece_and_cyl_on_compact (Dc y) (isCompact_closedBall _ _) h34_sub hKp34
          (ε := 1 / 4) (by norm_num))] with k hck
      have hbV := hck.1
      have hpiece0 := (hck.2 0 (Metric.mem_closedBall_self (by positivity))).2.1
      have hshift : ∀ z ∈ Metric.ball (0 : ℂ) (3 * r₀ y / 4),
          |((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1 := by
        intro z hz
        have hzcb := Metric.ball_subset_closedBall hz
        have h1 := (hck.2 z hzcb).2.2.2
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (h34_sub hzcb)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have h2 := hW_s (LP.qLim (Dc y) z).2 (hWcb y (htK y hy) z
          (Metric.closedBall_subset_closedBall (by linarith [hr₀ y (htK y hy)]) hzcb))
        rw [hbr] at h1
        have htri := abs_sub_le
          (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i)
          (Dom.tree.cylinder i c (LP.qLim (Dc y) z).2).2 s₀
        have hsub_eq : ((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i) =
            (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc y) (LS.φ k) z).1)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i) - s₀ := by ring
        rw [hsub_eq]; linarith
      obtain ⟨-, hup⟩ := LS.hol_and_energy_on_open (Dc y) hbV Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans h34_sub)
        (fun z hz => (hck.2 z (Metric.ball_subset_closedBall hz)).1) hpiece0 hshift
      have hbox : (LP.qSeq (Dc y) (LS.φ k) 0).1 =
          (LP.rep (LS.φ k)).tree.main (Dom.pieceIdx (LP.ρ (LS.φ k)) i) →
          ∀ z ∈ Metric.ball (0 : ℂ) (3 * r₀ y / 4),
            dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).1
              (Dom.tree.cylinder i c default).1 < 1 / 4 ∧
            |((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
              ((Dom.tree.cylinder i c default).2 + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1 / 4 := by
        intro _ z hz
        have hzcb := Metric.ball_subset_closedBall hz
        have hinfo := hck.2 z hzcb
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (h34_sub hzcb)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have hdt := hinfo.2.2.1; have hds := hinfo.2.2.2
        rw [hinfo.2.1, hbr, bubble_coord Dom.tree i c hc hbub (LP.qLim (Dc y) z).2 default] at hdt hds
        refine ⟨hdt, ?_⟩
        have heq : ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            ((Dom.tree.cylinder i c default).2 + Dom.sShift (LP.ρ (LS.φ k)) i) =
            (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq (Dc y) (LS.φ k) z).1 (LP.qSeq (Dc y) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i) - (Dom.tree.cylinder i c default).2 := by ring
        rw [heq]; exact hds
      refine le_trans (lintegral_mono_set hcb_ball) ?_
      refine le_trans (hup _ _ (1 / 4) (by norm_num) (by norm_num) hbox) ?_
      refine mul_le_mul_left' (add_le_add ((floerEnergyOn_le_total _ _).trans (hEmax _ _)) ?_) _
      exact (ENNReal.ofReal_le_ofReal (by norm_num : (2 * (1 / 4 : ℝ)) ^ 2 ≤ 1)).trans
        (by rw [ENNReal.ofReal_one])
    -- Map Ep y into closedBall 0 (r₀ y / 2) via localEnergy_chart_open
    have hEp_le : GW.localEnergy GT.J_big h (Ep y) ≤
        GW.localEnergy GT.J_big (LS.discLim (Dc y)) (Metric.closedBall (0 : ℂ) (r₀ y / 2)) := by
      have hball_sub : Metric.ball (0 : ℂ) (r₀ y) ⊆ Metric.ball (0 : ℂ) (Dc y).r :=
        Metric.ball_subset_closedBall.trans (hsub y (htK y hy))
      let Qy : Set ℂ := Metric.closedBall (0 : ℂ) (r₀ y / 2) ∩
        (fun z => (LP.qLim (Dc y) z).2) ⁻¹' ch.source
      have hq2c : ContinuousOn (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y)) :=
        (continuous_snd.comp_continuousOn (LP.qLim_contOn (Dc y))).mono hball_sub
      have hQym : MeasurableSet Qy := by
        have hopen := hq2c.isOpen_inter_preimage Metric.isOpen_ball ch.open_source
        have heq : Qy = Metric.closedBall (0 : ℂ) (r₀ y / 2) ∩
            (Metric.ball (0 : ℂ) (r₀ y) ∩ (fun z => (LP.qLim (Dc y) z).2) ⁻¹' ch.source) := by
          ext z; exact ⟨fun hz => ⟨hz.1, Metric.closedBall_subset_ball (by linarith [hr₀ y (htK y hy)]) hz.1, hz.2⟩,
            fun hz => ⟨hz.1, hz.2.2⟩⟩
        rw [heq]; exact measurableSet_closedBall.inter hopen.measurableSet
      have hEp_sub : Ep y ⊆ (fun z => ch (LP.qLim (Dc y) z).2) '' Qy := by
        intro w hw
        have hwΩ : w ∈ Ω y := hw.1.2
        have hlamw : (Dc y).lam LP.b0 (χ y (ch.symm w)) = emb (ch.symm w) :=
          ((Dc y).eq_lam LP.b0 (Dc y).mem_V _ hwΩ.2.2.1).2
        have hqw : (LP.qLim (Dc y) (χ y (ch.symm w))).2 = ch.symm w := by
          unfold LimPatch.qLim; rw [hlamw]; simp [emb]
        refine ⟨χ y (ch.symm w), ⟨Metric.ball_subset_closedBall hwΩ.2.2.2, ?_⟩, ?_⟩
        · show (LP.qLim (Dc y) (χ y (ch.symm w))).2 ∈ ch.source
          rw [hqw]; exact ch.map_target hwΩ.1
        · show ch (LP.qLim (Dc y) (χ y (ch.symm w))).2 = w
          rw [hqw, ch.right_inv hwΩ.1]
      have hq2_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (LP.qLim (Dc y) z).2)
          (Metric.ball (0 : ℂ) (r₀ y)) :=
        (Dom.L_lim.presentation.forwardHolomorphic c).comp
          (LP.e0.lift.contMDiff.comp_contMDiffOn (((Dc y).hol_lam LP.b0 (Dc y).mem_V).mono hball_sub))
          fun z hz => (LP.qLim_branch_const (Dc y) (hball_sub hz)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
      have hq2_inj : InjOn (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y)) := by
        intro z₁ hz₁ z₂ hz₂ hz
        have h1 := (LP.qLim_branch_const (Dc y) (hball_sub hz₁)).trans
          (LP.qLim_branch_const (Dc y) (hball_sub hz₂)).symm
        exact (Dc y).injOn_lam (Dc y).mem_V (hball_sub hz₁) (hball_sub hz₂)
          (LP.e0.lift.injective (Dom.L_lim.presentation.normal.injective (Prod.ext h1 hz)))
      have hq2_maps : MapsTo (fun z => (LP.qLim (Dc y) z).2) (Metric.ball (0 : ℂ) (r₀ y))
          (W ∩ emb ⁻¹' (LP.P.obj LP.b0).val.curve.branchPointsᶜ) := by
        intro z hz
        refine ⟨hWcb y (htK y hy) z (Metric.ball_subset_closedBall hz), ?_⟩
        have hbr : (LP.qLim (Dc y) z).1 = c :=
          (LP.qLim_branch_const (Dc y) (hball_sub hz)).trans (congrArg Prod.fst (hq0 y (htK y hy)))
        have hp_eq : (c, (LP.qLim (Dc y) z).2) = LP.qLim (Dc y) z := Prod.ext hbr.symm rfl
        have hemb_eq : emb (LP.qLim (Dc y) z).2 = (Dc y).lam LP.b0 z := by
          simp only [emb, hp_eq]; simp [LimPatch.qLim]
        rw [mem_preimage, hemb_eq]
        exact (Dc y).not_branch (Dc y).mem_V (hball_sub hz)
      have hch := localEnergy_chart_open GT.J_big (g := LS.lift) hnonbranch_open
        (fun z hz => LS.crAt_of_nonNodal hNC hc hW hW_sub hW_s hz.1 hz.2)
        Metric.isOpen_ball hq2_hol hq2_inj hq2_maps x₀ hQym
        (fun z hz => ⟨Metric.closedBall_subset_ball (by linarith [hr₀ y (htK y hy)]) hz.1, hz.2⟩)
      exact le_trans (lintegral_mono_set hEp_sub) (le_trans hch.le (lintegral_mono_set inter_subset_left))
    exact ne_top_of_le_ne_top hCtot (hEp_le.trans hEfin_ball)
  -- Conclude via inner compact approximation of Ep y
  have hsum : ∑ y ∈ t, GW.localEnergy GT.J_big h (Ep y) ≤ Ctot := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : ((ε : ℝ≥0∞) / (t.card + 1)) ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨by simpa using hε.ne',
        ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩⟩
    have happrox : ∀ y ∈ t, ∃ F : Set ℂ, F ⊆ Ep y ∧ IsCompact F ∧
        GW.localEnergy GT.J_big h (Ep y) ≤ GW.localEnergy GT.J_big h F + (ε : ℝ≥0∞) / (t.card + 1) := by
      intro y hy
      obtain ⟨η, hη, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
        (μ := volume.restrict (Ep y))
        (f := fun w => ENNReal.ofReal (GW.energyDensity GT.J_big h w)) (hfin y hy) hε'
      have hvol : volume (Ep y) ≠ ⊤ :=
        ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (diff_subset.trans inter_subset_left))
      haveI : (volume : Measure ℂ).InnerRegularCompactLTTop := complex_volume_innerRegularCompactLTTop
      obtain ⟨F, hF, hFc, hFv⟩ := (hEm y).exists_isCompact_diff_lt hvol hη.ne'
      refine ⟨F, hF, hFc, ?_⟩
      have h1 := hsmall (Ep y \ F) (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hFv)
      rw [Measure.restrict_restrict ((hEm y).diff hFc.isClosed.measurableSet),
        inter_eq_left.2 diff_subset] at h1
      have h2 : GW.localEnergy GT.J_big h (Ep y) ≤
          GW.localEnergy GT.J_big h F + GW.localEnergy GT.J_big h (Ep y \ F) := by
        refine le_trans (lintegral_mono_set (s := Ep y) (t := F ∪ (Ep y \ F)) (by rw [union_diff_cancel hF])) ?_
        refine le_trans (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl) ?_
        rw [lintegral_add_measure]; exact le_rfl
      exact h2.trans (add_le_add le_rfl h1.le)
    choose! F hF hFc hFle using happrox
    have hFsum := hFsum_bound F hFc (fun y hy => (hF y hy).trans (diff_subset.trans inter_subset_right))
      (fun y hy y' hy' hne => (hEd y hy y' hy' hne).mono (hF y hy) (hF y' hy'))
    refine le_trans (Finset.sum_le_sum hFle) ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add hFsum ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_trans (mul_le_mul_right' (show (t.card : ℝ≥0∞) ≤ t.card + 1 from le_self_add) _)
      ENNReal.mul_div_le
  exact le_trans (lintegral_mono_set hcover) (le_trans (lintegral_finset_cover_le t Ep _) hsum)

end LiftSlice

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
