import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.SetSep
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.ComplexMeasure

/-!
# Finite Punctured-Disc Energy on Main Branches

Proves a uniform finite upper bound on `GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) K`
for every compact subset `K ⊆ Metric.ball w₀ δ \ {w₀}` around a bubble node on a main branch
`c = Dom.tree.main i`. Tiling the cylinder-coordinate square `[w₀.re - δ, w₀.re + δ] ×
[w₀.im - δ, w₀.im + δ]` by an `M × M` grid below the Lebesgue number of the `DiscChart` cover
gives at most `M²` squares of side `2δ / M`, whose `T²`-area defect sums to at most
`M² · (4δ / M)² = 16 δ²`, completely independent of `K` and `M`.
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

private lemma eq_of_angleCircle_coe_eq_of_abs_sub_lt {a b : ℝ}
    (heq : (a : AN.AngleCircle) = (b : AN.AngleCircle)) (h : |a - b| < 2 * Real.pi) : a = b := by
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
  dsimp only at hk
  rw [zsmul_eq_mul] at hk
  have hba : b - a = (k : ℝ) * (2 * Real.pi) := by linarith
  by_cases hk0 : k = 0
  · subst hk0; simp at hba; linarith
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk0
    have h2 : 2 * Real.pi ≤ |b - a| := by
      rw [hba, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [abs_sub_comm] at h2
    linarith

/-- Uniform compact energy bound in `liftC Dom.tree i` coordinates on a punctured ball around
a bubble node on the main branch `c = Dom.tree.main i`. -/
theorem localEnergy_main_compact_le (hE : FloerEnergyFacts σ γm γp) (hNC : S.NoConcentration)
    (hcm : c = Dom.tree.main i)
    {W : Set AN.RiemannSphere} (hW : IsOpen W)
    (hW_sub : W ⊆ AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
    (hW_s : ∀ y ∈ W, |(Dom.tree.cylinder i c y).2 - s₀| < 1 / 2)
    {w₀ : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8) (hδpi : δ < Real.pi / 4)
    (hBoxW : ∀ w : ℂ, |w.re - w₀.re| ≤ δ → |w.im - w₀.im| ≤ δ → liftC Dom.tree i w ∈ W)
    (hBoxNB : ∀ w : ℂ, |w.re - w₀.re| ≤ δ → |w.im - w₀.im| ≤ δ → w ≠ w₀ →
      LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, liftC Dom.tree i w)) ∉
        (LP.P.obj LP.b0).val.curve.branchPoints)
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ Metric.ball w₀ δ \ {w₀}) :
    GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) K ≤
      ENNReal.ofReal GT.C_upper * ((hE.energyBound.choose : ℝ≥0∞) + ENNReal.ofReal (16 * δ ^ 2)) := by
  classical
  have hc : Dom.tree.pieceOf c = i := hcm ▸ Dom.tree.main_piece i
  set Emax : ℝ≥0 := hE.energyBound.choose
  have hEmax : ∀ (k' : ℕ) (a : FloerTrajectory σ γm γp k'), floerTotalEnergy σ a.toData ≤ Emax :=
    hE.energyBound.choose_spec
  set Ctot : ℝ≥0∞ := ENNReal.ofReal GT.C_upper * ((Emax : ℝ≥0∞) + ENNReal.ofReal (16 * δ ^ 2))
  by_cases hKempty : K = ∅
  · subst hKempty; simp [GW.localEnergy]
  have hKne : K.Nonempty := nonempty_iff_ne_empty.2 hKempty
  let emb : AN.RiemannSphere → (LP.P.obj LP.b0).val.curve.N :=
    fun y => LP.e0.lift.symm (Dom.L_lim.presentation.normal.symm (c, y))
  have hemb_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω emb :=
    LP.e0.lift.symm.contMDiff.comp (Dom.L_lim.presentation.inverseHolomorphic c)
  have hlift_inj : ∀ w₁ w₂ : ℂ, |w₁.im - w₀.im| ≤ δ → |w₂.im - w₀.im| ≤ δ →
      liftC Dom.tree i w₁ = liftC Dom.tree i w₂ → w₁ = w₂ := by
    intro w₁ w₂ h1 h2 heq
    have hcyl := congrArg (Dom.tree.cylinder i (Dom.tree.main i)) heq
    rw [liftC_cyl, liftC_cyl] at hcyl
    have hre : w₁.re = w₂.re := congrArg Prod.snd hcyl
    have him_c : (w₁.im : AN.AngleCircle) = (w₂.im : AN.AngleCircle) := congrArg Prod.fst hcyl
    have hdiff : |w₁.im - w₂.im| < 2 * Real.pi := by
      have := abs_sub_le w₁.im w₀.im w₂.im
      rw [abs_sub_comm w₀.im w₂.im] at this
      linarith
    exact Complex.ext hre (eq_of_angleCircle_coe_eq_of_abs_sub_lt him_c hdiff)
  have hKbox : ∀ y ∈ K, |y.re - w₀.re| < δ ∧ |y.im - w₀.im| < δ ∧ y ≠ w₀ := by
    intro y hy
    have hd : ‖y - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using (hKsub hy).1
    refine ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_abs (y - w₀)) hd,
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_abs (y - w₀)) hd, (hKsub hy).2⟩
  -- Build DiscChart cover around every y ∈ K
  have hex : ∀ y ∈ K, ∃ (Dc : DiscChart LP.P LP.b0) (r₀ : ℝ), 0 < r₀ ∧
      Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r₀, (LP.qLim Dc z).2 ∈ W) ∧
      GW.HolomorphicOn GT.J_big (LS.discLim Dc) (Metric.ball (0 : ℂ) r₀) ∧
      (∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) r₀ →
        Tendsto (fun k => GW.localEnergy GT.J_big (LS.discSeq Dc k) Q) atTop
          (𝓝 (GW.localEnergy GT.J_big (LS.discLim Dc) Q))) ∧
      LP.qLim Dc 0 = (c, liftC Dom.tree i y) := by
    intro y hy
    obtain ⟨hre, him, hne⟩ := hKbox y hy
    obtain ⟨Dc, -, hlam⟩ := exists_discChart LP.P LP.hhol LP.b0 (emb (liftC Dom.tree i y))
      (hBoxNB y hre.le him.le hne) univ isOpen_univ (mem_univ _)
    have hq0 : LP.qLim Dc 0 = (c, liftC Dom.tree i y) := by
      unfold LimPatch.qLim; rw [hlam]; simp [emb]
    obtain ⟨r₀, hr₀, hsub, hWcb, hholo, hen⟩ :=
      LS.disc_holomorphic hNC hc hW hW_sub hW_s Dc (hBoxW y hre.le him.le) hq0
    exact ⟨Dc, r₀, hr₀, hsub, hWcb, hholo, hen, hq0⟩
  haveI : Nonempty (DiscChart LP.P LP.b0) := by
    obtain ⟨y, hy⟩ := hKne; obtain ⟨Dc, -⟩ := hex y hy; exact ⟨Dc⟩
  choose! Dc r₀ hr₀ hsub hWcb hholo hen hq0 using hex
  let BoxO : Set ℂ := {w : ℂ | |w.re - w₀.re| < δ ∧ |w.im - w₀.im| < δ ∧ w ≠ w₀}
  have hBoxO_open : IsOpen BoxO := by
    have h1 : IsOpen {w : ℂ | |w.re - w₀.re| < δ} :=
      isOpen_Iio.preimage ((Complex.continuous_re.sub continuous_const).abs)
    have h2 : IsOpen {w : ℂ | |w.im - w₀.im| < δ} :=
      isOpen_Iio.preimage ((Complex.continuous_im.sub continuous_const).abs)
    exact h1.inter (h2.inter isClosed_singleton.isOpen_compl)
  let τ : ℂ → ℂ → ℂ := fun y w => (Dc y).φ (pt LP.P LP.b0 (emb (liftC Dom.tree i w)))
  let Ω : ℂ → Set ℂ := fun y =>
    BoxO ∩ (fun w => pt LP.P LP.b0 (emb (liftC Dom.tree i w))) ⁻¹' (Dc y).W ∩
      (τ y) ⁻¹' Metric.ball (0 : ℂ) (r₀ y / 2)
  have hpt_cont : Continuous (fun w => pt LP.P LP.b0 (emb (liftC Dom.tree i w))) :=
    (continuous_pt LP.P LP.b0).comp (hemb_hol.continuous.comp (liftC_contMDiff Dom.tree i).continuous)
  have hΩo : ∀ y, IsOpen (Ω y) := fun y => by
    have hW1 : IsOpen (BoxO ∩ (fun w => pt LP.P LP.b0 (emb (liftC Dom.tree i w))) ⁻¹' (Dc y).W) :=
      hBoxO_open.inter ((Dc y).isOpen_W.preimage hpt_cont)
    have hτc : ContinuousOn (τ y) (BoxO ∩ (fun w => pt LP.P LP.b0 (emb (liftC Dom.tree i w))) ⁻¹' (Dc y).W) :=
      ((Dc y).hol_inv LP.b0 (Dc y).mem_V).continuousOn.comp
        (hemb_hol.continuous.comp (liftC_contMDiff Dom.tree i).continuous).continuousOn
        fun _ hw => hw.2
    exact hτc.isOpen_inter_preimage hW1 Metric.isOpen_ball
  have hself : ∀ y ∈ K, y ∈ Ω y := fun y hy => by
    obtain ⟨hre, him, hne⟩ := hKbox y hy
    have hlam0 : (Dc y).lam LP.b0 0 = emb (liftC Dom.tree i y) := by
      have h1 := hq0 y hy
      unfold LimPatch.qLim at h1
      have h2 := congrArg (LP.e0.lift.symm ∘ Dom.L_lim.presentation.normal.symm) h1
      simpa [emb] using h2
    have hpt : pt LP.P LP.b0 (emb (liftC Dom.tree i y)) = (Dc y).ψ 0 LP.b0 := by
      rw [← (Dc y).pt_lam LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos), hlam0]
    refine ⟨⟨⟨hre, him, hne⟩, ?_⟩, ?_⟩
    · show pt LP.P LP.b0 (emb (liftC Dom.tree i y)) ∈ (Dc y).W
      rw [hpt]; exact (Dc y).mem_W LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos)
    · show τ y y ∈ Metric.ball (0 : ℂ) (r₀ y / 2)
      dsimp only [τ]; rw [hpt, (Dc y).φ_ψ LP.b0 (Dc y).mem_V 0 (Metric.mem_ball_self (Dc y).pos)]
      exact Metric.mem_ball_self (half_pos (hr₀ y hy))
  -- Lebesgue number η > 0 for the cover {Ω y} of K
  have hleb : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ K, ∃ y ∈ K, Metric.ball w η ⊆ Ω y := by
    have hrad : ∀ y ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball y (2 * ρ) ⊆ Ω y := fun y hy => by
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 (hΩo y) y (hself y hy)
      exact ⟨r / 2, by positivity, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hbr⟩
    choose! ρ hρ_pos hρ_sub using hrad
    obtain ⟨t₀, ht₀K, ht₀cov⟩ := hK.elim_nhds_subcover (fun y => Metric.ball y (ρ y))
      (fun y hy => Metric.ball_mem_nhds y (hρ_pos y hy))
    have ht₀ne : t₀.Nonempty := by
      obtain ⟨w, hw⟩ := hKne
      obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (ht₀cov hw)
      exact ⟨y, hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ := t₀.exists_min_image ρ ht₀ne
    refine ⟨ρ y₀, hρ_pos y₀ (ht₀K y₀ hy₀), fun w hw => ?_⟩
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (ht₀cov hw)
    refine ⟨y, ht₀K y hy, fun z hz => hρ_sub y (ht₀K y hy) ?_⟩
    rw [Metric.mem_ball] at hwy hz ⊢
    linarith [dist_triangle z w y, hmin y hy]
  obtain ⟨η, hη_pos, hleb⟩ := hleb
  -- Pick grid resolution M ≥ 1 with 4 * δ / M < η
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * δ / η)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_lt : 4 * δ / (M : ℝ) < η := by
    rw [div_lt_iff₀ hM_pos]
    rw [div_lt_iff₀ hη_pos] at hM₀
    have : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self M₀
    nlinarith
  let h : ℝ := 2 * δ / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  let xL : Fin M × Fin M → ℝ := fun p => w₀.re - δ + h * (p.1.val : ℝ)
  let xR : Fin M × Fin M → ℝ := fun p => w₀.re - δ + h * ((p.1.val : ℝ) + 1)
  let yL : Fin M × Fin M → ℝ := fun p => w₀.im - δ + h * (p.2.val : ℝ)
  let yR : Fin M × Fin M → ℝ := fun p => w₀.im - δ + h * ((p.2.val : ℝ) + 1)
  let wC : Fin M × Fin M → ℂ := fun p => ⟨(xL p + xR p) / 2, (yL p + yR p) / 2⟩
  let Sq : Fin M × Fin M → Set ℂ := fun p =>
    {w : ℂ | xL p ≤ w.re ∧ w.re ≤ xR p ∧ yL p ≤ w.im ∧ w.im ≤ yR p}
  let SqO : Fin M × Fin M → Set ℂ := fun p =>
    {w : ℂ | xL p < w.re ∧ w.re < xR p ∧ yL p < w.im ∧ w.im < yR p}
  let I : Finset (Fin M × Fin M) := Finset.univ.filter fun p => (Sq p ∩ K).Nonempty
  have hSq_sub : ∀ p ∈ I, ∃ y ∈ K, Sq p ⊆ Ω y := by
    intro p hp
    obtain ⟨w_hit, hwSq, hwK⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨y, hyK, hball⟩ := hleb w_hit hwK
    refine ⟨y, hyK, fun w hw => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hxR : xR p = xL p + h := by dsimp only [xL, xR]; ring
    have hyR : yR p = yL p + h := by dsimp only [yL, yR]; ring
    have hre : |w.re - w_hit.re| ≤ h := abs_le.2 ⟨by linarith [hw.1, hwSq.2.1], by linarith [hw.2.1, hwSq.1]⟩
    have him : |w.im - w_hit.im| ≤ h := abs_le.2 ⟨by linarith [hw.2.2.1, hwSq.2.2.2], by linarith [hw.2.2.2, hwSq.2.2.1]⟩
    have hnorm := complex_norm_le_abs_re_add_abs_im (w - w_hit)
    simp only [Complex.sub_re, Complex.sub_im] at hnorm
    linarith [show 2 * h = 4 * δ / (M : ℝ) by dsimp only [h]; ring]
  choose! yOf hyOfK hSqΩ using hSq_sub
  -- For each n : ℕ, shrink each square p ∈ I inside SqO p and bound the sum over I
  have hsum_F : ∀ m_idx : ℕ,
      let α : ℝ := 1 / ((m_idx : ℝ) + 5)
      let F : Fin M × Fin M → Set ℂ := fun p =>
        {w : ℂ | xL p + 2 * α * h ≤ w.re ∧ w.re ≤ xR p - 2 * α * h ∧
          yL p + 2 * α * h ≤ w.im ∧ w.im ≤ yR p - 2 * α * h}
      ∑ p ∈ I, GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (F p) ≤ Ctot := by
    intro m_idx α F
    have hα_pos : 0 < α := by positivity
    have hα_lt : α < 1 / 4 := by
      dsimp only [α]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (m_idx : ℝ) := Nat.cast_nonneg m_idx
      linarith
    have hαh : 0 < α * h := mul_pos hα_pos hh_pos
    let K_F : Fin M × Fin M → Set ℂ := fun p =>
      {w : ℂ | xL p + α * h ≤ w.re ∧ w.re ≤ xR p - α * h ∧
        yL p + α * h ≤ w.im ∧ w.im ≤ yR p - α * h}
    have hrect_comp : ∀ a b c' d' : ℝ,
        IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c' ≤ w.im ∧ w.im ≤ d'} := fun a b c' d' => by
      have heq : {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c' ≤ w.im ∧ w.im ≤ d'} =
          Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc a b ×ˢ Set.Icc c' d') := by
        ext w
        simp only [mem_setOf_eq, mem_preimage, mem_prod, mem_Icc,
          ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, and_assoc]
      rw [heq]
      exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
        (isCompact_Icc.prod isCompact_Icc)
    have hF_comp : ∀ p, IsCompact (F p) := fun p => hrect_comp _ _ _ _
    have hKF_comp : ∀ p, IsCompact (K_F p) := fun p => hrect_comp _ _ _ _
    have hF_sub_KF : ∀ p, F p ⊆ K_F p := fun p w hw =>
      ⟨by nlinarith [hw.1], by nlinarith [hw.2.1], by nlinarith [hw.2.2.1], by nlinarith [hw.2.2.2]⟩
    have hKF_sub_SqO : ∀ p, K_F p ⊆ SqO p := fun p w hw =>
      ⟨by nlinarith [hw.1], by nlinarith [hw.2.1], by nlinarith [hw.2.2.1], by nlinarith [hw.2.2.2]⟩
    have hSqO_sub_Sq : ∀ p, SqO p ⊆ Sq p := fun p w hw =>
      ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    have hSqO_disj : ∀ p p' : Fin M × Fin M, p ≠ p' → Disjoint (SqO p) (SqO p') := by
      intro p p' hne
      rw [Set.disjoint_left]
      intro w hwp hwp'
      have h1 : p.1.val ≠ p'.1.val ∨ p.2.val ≠ p'.2.val := by
        by_contra hall; push_neg at hall
        exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
      rcases h1 with h1 | h2
      · rcases lt_or_gt_of_ne h1 with hlt | hlt
        · have : (p.1.val : ℝ) + 1 ≤ (p'.1.val : ℝ) := by exact_mod_cast hlt
          have : xR p ≤ xL p' := by dsimp only [xR, xL]; nlinarith
          linarith [hwp.2.1, hwp'.1]
        · have : (p'.1.val : ℝ) + 1 ≤ (p.1.val : ℝ) := by exact_mod_cast hlt
          have : xR p' ≤ xL p := by dsimp only [xR, xL]; nlinarith
          linarith [hwp'.2.1, hwp.1]
      · rcases lt_or_gt_of_ne h2 with hlt | hlt
        · have : (p.2.val : ℝ) + 1 ≤ (p'.2.val : ℝ) := by exact_mod_cast hlt
          have : yR p ≤ yL p' := by dsimp only [yR, yL]; nlinarith
          linarith [hwp.2.2.2, hwp'.2.2.1]
        · have : (p'.2.val : ℝ) + 1 ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
          have : yR p' ≤ yL p := by dsimp only [yR, yL]; nlinarith
          linarith [hwp'.2.2.2, hwp.2.2.1]
    -- Change of variables from F p to Q p := τ (yOf p) '' F p
    let Q : Fin M × Fin M → Set ℂ := fun p => τ (yOf p) '' F p
    let KU : Fin M × Fin M → Set ℂ := fun p => τ (yOf p) '' K_F p
    have hτ_hol : ∀ p ∈ I, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (τ (yOf p)) (Ω (yOf p)) := fun p _ =>
      ((Dc (yOf p)).hol_inv LP.b0 (Dc (yOf p)).mem_V).comp
        (f := fun w => emb (liftC Dom.tree i w))
        (hemb_hol.comp (liftC_contMDiff Dom.tree i)).contMDiffOn
        (fun _ hw => hw.1.2)
    have hτ_inj : ∀ p ∈ I, InjOn (τ (yOf p)) (Ω (yOf p)) := by
      intro p _ w₁ hw₁ w₂ hw₂ heq
      have hlam1 := ((Dc (yOf p)).eq_lam LP.b0 (Dc (yOf p)).mem_V _ hw₁.1.2).2
      have hlam2 := ((Dc (yOf p)).eq_lam LP.b0 (Dc (yOf p)).mem_V _ hw₂.1.2).2
      have hemb_eq : emb (liftC Dom.tree i w₁) = emb (liftC Dom.tree i w₂) := by
        change (Dc (yOf p)).φ (pt LP.P LP.b0 (emb (liftC Dom.tree i w₁))) =
          (Dc (yOf p)).φ (pt LP.P LP.b0 (emb (liftC Dom.tree i w₂))) at heq
        rw [← hlam1, ← hlam2, heq]
      have hlift_eq : liftC Dom.tree i w₁ = liftC Dom.tree i w₂ := by
        have := congrArg (Prod.snd ∘ Dom.L_lim.presentation.normal ∘ LP.e0.lift) hemb_eq
        simpa [emb] using this
      exact hlift_inj w₁ w₂ hw₁.1.1.2.1.le hw₂.1.1.2.1.le hlift_eq
    have hQ_energy : ∀ p ∈ I, GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (F p) =
        GW.localEnergy GT.J_big (LS.discLim (Dc (yOf p))) (Q p) := by
      intro p hp
      have hy := hyOfK p hp
      have hFΩ : F p ⊆ Ω (yOf p) := (hF_sub_KF p).trans ((hKF_sub_SqO p).trans ((hSqO_sub_Sq p).trans (hSqΩ p hp)))
      have hpull := localEnergy_hol_pullback GT.J_big Metric.isOpen_ball (hholo (yOf p) hy)
        (hΩo (yOf p)) (hF_comp p).isClosed.measurableSet hFΩ (hτ_hol p hp) (hτ_inj p hp)
        (fun w hw => Metric.ball_subset_ball (by linarith [hr₀ (yOf p) hy]) hw.2)
      rw [hpull]
      refine localEnergy_congr GT.J_big (hΩo (yOf p)) (fun w hw => ?_)
        (hF_comp p).isClosed.measurableSet hFΩ
      have hlam := ((Dc (yOf p)).eq_lam LP.b0 (Dc (yOf p)).mem_V _ hw.1.2).2
      show LS.lift (liftC Dom.tree i w) = LS.lift (LP.qLim (Dc (yOf p)) (τ (yOf p) w)).2
      unfold LimPatch.qLim; rw [hlam]; simp [emb]
    have hQ_comp : ∀ p ∈ I, IsCompact (Q p) := fun p hp =>
      (hF_comp p).image_of_continuousOn
        ((hτ_hol p hp).continuousOn.mono ((hF_sub_KF p).trans ((hKF_sub_SqO p).trans
          ((hSqO_sub_Sq p).trans (hSqΩ p hp)))))
    have hKU_comp : ∀ p ∈ I, IsCompact (KU p) := fun p hp =>
      (hKF_comp p).image_of_continuousOn
        ((hτ_hol p hp).continuousOn.mono ((hKF_sub_SqO p).trans ((hSqO_sub_Sq p).trans (hSqΩ p hp))))
    have hKU_sub : ∀ p ∈ I, KU p ⊆ Metric.ball (0 : ℂ) (r₀ (yOf p) / 2) := fun p hp => by
      rintro _ ⟨w, hw, rfl⟩
      exact (hSqΩ p hp (hSqO_sub_Sq p (hKF_sub_SqO p hw))).2
    have hKU_r : ∀ p ∈ I, KU p ⊆ Metric.ball (0 : ℂ) (Dc (yOf p)).r := fun p hp =>
      (hKU_sub p hp).trans ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hr₀ (yOf p) (hyOfK p hp)]))).trans
          (hsub (yOf p) (hyOfK p hp)))
    rw [Finset.sum_congr rfl hQ_energy]
    have hlim : Tendsto (fun k => ∑ p ∈ I, GW.localEnergy GT.J_big (LS.discSeq (Dc (yOf p)) k) (Q p))
        atTop (𝓝 (∑ p ∈ I, GW.localEnergy GT.J_big (LS.discLim (Dc (yOf p))) (Q p))) :=
      tendsto_finset_sum _ fun p hp => hen (yOf p) (hyOfK p hp) (Q p) (hQ_comp p hp)
        ((image_subset _ (hF_sub_KF p)).trans ((hKU_sub p hp).trans
          (Metric.ball_subset_ball (by linarith [hr₀ (yOf p) (hyOfK p hp)]))))
    refine le_of_tendsto hlim ?_
    -- Open neighborhood U p of Q p inside KU p via cylinder-coordinate box
    let radU : ℝ := (1 - 2 * α) * h / 2
    have hradU_pos : 0 < radU := by dsimp only [radU]; nlinarith
    let Ucyl : Fin M × Fin M → Set AN.Cylinder := fun p =>
      {q : AN.Cylinder | dist q.1 ((wC p).im : AN.AngleCircle) < radU ∧ |q.2 - (wC p).re| < radU}
    have hUcyl_open : ∀ p, IsOpen (Ucyl p) := fun p =>
      (isOpen_Iio.preimage (continuous_fst.dist continuous_const)).inter
        (isOpen_Iio.preimage ((continuous_snd.sub continuous_const).abs))
    let U : Fin M × Fin M → Set ℂ := fun p =>
      Metric.ball (0 : ℂ) (r₀ (yOf p) / 2) ∩
        (fun z => Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2) ⁻¹' (Ucyl p)
    have hU_open : ∀ p ∈ I, IsOpen (U p) := fun p hp => by
      have hy := hyOfK p hp
      have hsub_half : Metric.ball (0 : ℂ) (r₀ (yOf p) / 2) ⊆ Metric.ball (0 : ℂ) (Dc (yOf p)).r :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
          (by linarith [hr₀ (yOf p) hy]))).trans (hsub (yOf p) hy)
      have hq2c : ContinuousOn (fun z => (LP.qLim (Dc (yOf p)) z).2)
          (Metric.ball (0 : ℂ) (r₀ (yOf p) / 2)) :=
        (continuous_snd.comp_continuousOn (LP.qLim_contOn (Dc (yOf p)))).mono hsub_half
      have hcylc : ContinuousOn (fun z => Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2)
          (Metric.ball (0 : ℂ) (r₀ (yOf p) / 2)) :=
        (continuousOn_cylinder Dom.tree i c hc).comp hq2c fun z hz =>
          hW_sub (hWcb (yOf p) hy z (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr₀ (yOf p) hy]) hz)))
      exact hcylc.isOpen_inter_preimage Metric.isOpen_ball (hUcyl_open p)
    have hQU : ∀ p ∈ I, Q p ⊆ U p := by
      rintro p hp _ ⟨w, hwF, rfl⟩
      have hwΩ := hSqΩ p hp (hSqO_sub_Sq p (hKF_sub_SqO p (hF_sub_KF p hwF)))
      have hlam := ((Dc (yOf p)).eq_lam LP.b0 (Dc (yOf p)).mem_V _ hwΩ.1.2).2
      have hq2 : (LP.qLim (Dc (yOf p)) (τ (yOf p) w)).2 = liftC Dom.tree i w := by
        unfold LimPatch.qLim; rw [hlam]; simp [emb]
      refine ⟨hwΩ.2, ?_⟩
      show Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) (τ (yOf p) w)).2 ∈ Ucyl p
      rw [hq2, hcm, liftC_cyl]
      have hxc : (wC p).re = xL p + h / 2 := by dsimp only [wC, xL, xR]; ring
      have hyc : (wC p).im = yL p + h / 2 := by dsimp only [wC, yL, yR]; ring
      have hxR : xR p = xL p + h := by dsimp only [xL, xR]; ring
      have hyR : yR p = yL p + h := by dsimp only [yL, yR]; ring
      have hradU_eq : radU = h / 2 - α * h := by dsimp only [radU]; ring
      have h2α : 2 * α * h = 2 * (α * h) := by ring
      have hw1 : xL p + 2 * (α * h) ≤ w.re := by rw [← h2α]; exact hwF.1
      have hw2 : w.re ≤ xR p - 2 * (α * h) := by rw [← h2α]; exact hwF.2.1
      have hw3 : yL p + 2 * (α * h) ≤ w.im := by rw [← h2α]; exact hwF.2.2.1
      have hw4 : w.im ≤ yR p - 2 * (α * h) := by rw [← h2α]; exact hwF.2.2.2
      have hmid_lt : ∀ (a s d x : ℝ), 0 < d → a + 2 * d ≤ x → x ≤ (a + s) - 2 * d →
          |x - (a + s / 2)| < s / 2 - d := fun a s d x hd h1 h2 => by
        rw [abs_lt]; constructor <;> linarith
      have him_lt : |w.im - (wC p).im| < radU := by
        rw [hyc, hradU_eq]
        exact hmid_lt (yL p) h (α * h) w.im hαh hw3 (by rwa [← hyR])
      have hre_lt : |w.re - (wC p).re| < radU := by
        rw [hxc, hradU_eq]
        exact hmid_lt (xL p) h (α * h) w.re hαh hw1 (by rwa [← hxR])
      exact ⟨lt_of_le_of_lt (dist_angleCircle_le_abs w.im (wC p).im) him_lt, hre_lt⟩
    have hUKU : ∀ p ∈ I, U p ⊆ KU p := by
      intro p hp z hz
      have hy := hyOfK p hp
      have hz_r : z ∈ Metric.ball (0 : ℂ) (Dc (yOf p)).r :=
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
          (by linarith [hr₀ (yOf p) hy]))).trans (hsub (yOf p) hy) hz.1
      have hWmem : (LP.qLim (Dc (yOf p)) z).2 ∈ W := hWcb (yOf p) hy z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr₀ (yOf p) hy]) hz.1))
      obtain ⟨t', ht'_eq, ht'_dist⟩ := exists_real_of_dist_angleCircle_lt hz.2.1
      let w' : ℂ := ⟨(Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2).2, t'⟩
      have hw'KF : w' ∈ K_F p := by
        have hxc : (wC p).re = xL p + h / 2 := by dsimp only [wC, xL, xR]; ring
        have hyc : (wC p).im = yL p + h / 2 := by dsimp only [wC, yL, yR]; ring
        have hxR : xR p = xL p + h := by dsimp only [xL, xR]; ring
        have hyR : yR p = yL p + h := by dsimp only [yL, yR]; ring
        have hradU_eq : radU = h / 2 - α * h := by dsimp only [radU]; ring
        have hmid_mem : ∀ (a s d x : ℝ), |x - (a + s / 2)| < s / 2 - d →
            a + d ≤ x ∧ x ≤ (a + s) - d := fun a s d x hx => by
          have h1 := abs_lt.1 hx; constructor <;> linarith
        have hre_mem := hmid_mem (xL p) h (α * h)
          (Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2).2
          (by rw [← hxc, ← hradU_eq]; exact hz.2.2)
        have him_mem := hmid_mem (yL p) h (α * h) t'
          (by rw [← hyc, ← hradU_eq]; exact ht'_dist)
        show xL p + α * h ≤ w'.re ∧ w'.re ≤ xR p - α * h ∧
          yL p + α * h ≤ w'.im ∧ w'.im ≤ yR p - α * h
        dsimp only [w']
        exact ⟨hre_mem.1, by rw [hxR]; exact hre_mem.2, him_mem.1, by rw [hyR]; exact him_mem.2⟩
      have hlift_w' : liftC Dom.tree i w' = (LP.qLim (Dc (yOf p)) z).2 := by
        have hcyl_eq : Dom.tree.cylinder i (Dom.tree.main i) (liftC Dom.tree i w') =
            Dom.tree.cylinder i (Dom.tree.main i) (LP.qLim (Dc (yOf p)) z).2 := by
          rw [liftC_cyl]
          exact Prod.ext (by simpa [w', hcm] using ht'_eq) (by simp [w', hcm])
        have hmem_m : (LP.qLim (Dc (yOf p)) z).2 ∈ mainOpen Dom.tree i := by
          have h1 := hW_sub hWmem; rwa [hcm] at h1
        exact congrArg Subtype.val ((Dom.tree.mainEquiv i).injective
          (a₁ := ⟨liftC Dom.tree i w', (mem_mainOpen Dom.tree i _).mp (liftC_mem Dom.tree i w')⟩)
          (a₂ := ⟨(LP.qLim (Dc (yOf p)) z).2, (mem_mainOpen Dom.tree i _).mp hmem_m⟩) hcyl_eq)
      refine ⟨w', hw'KF, ?_⟩
      have hbr : (LP.qLim (Dc (yOf p)) z).1 = c :=
        (LP.qLim_branch_const (Dc (yOf p)) hz_r).trans (congrArg Prod.fst (hq0 (yOf p) hy))
      have hemb_eq : emb (liftC Dom.tree i w') = (Dc (yOf p)).lam LP.b0 z := by
        rw [hlift_w']; simp only [emb]; rw [← hbr]; simp [LimPatch.qLim]
      change (Dc (yOf p)).φ (pt LP.P LP.b0 (emb (liftC Dom.tree i w'))) = z
      rw [hemb_eq, (Dc (yOf p)).pt_lam LP.b0 (Dc (yOf p)).mem_V z hz_r,
        (Dc (yOf p)).φ_ψ LP.b0 (Dc (yOf p)).mem_V z hz_r]
    -- Apply uniform convergence & disjointness over p ∈ I
    have hh_lt : h < 1 / 2 := by
      dsimp only [h]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos M₀
      rw [div_lt_iff₀ hM_pos]; nlinarith
    have hcyl_all : ∀ᶠ k in atTop, ∀ p ∈ I, LP.b (LS.φ k) ∈ (Dc (yOf p)).V ∧ ∀ z ∈ KU p,
        (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2 ∈ AN.cylinderDomain (LP.rep (LS.φ k)).tree.main
          (LP.rep (LS.φ k)).tree.negEnd (LP.rep (LS.φ k)).tree.posEnd
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
          (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 ∧
        (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 =
          Dom.pieceIdx (LP.ρ (LS.φ k)) i ∧
        dist ((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
          (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).1
          (Dom.tree.cylinder i (LP.qLim (Dc (yOf p)) z).1 (LP.qLim (Dc (yOf p)) z).2).1 < min (1 / 4) (h / 2) ∧
        |(((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
          (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
          Dom.sShift (LP.ρ (LS.φ k)) i) -
          (Dom.tree.cylinder i (LP.qLim (Dc (yOf p)) z).1 (LP.qLim (Dc (yOf p)) z).2).2| < min (1 / 4) (h / 2) := by
      rw [eventually_all_finset]
      intro p hp
      have hy := hyOfK p hp
      have hKp : ∀ z ∈ KU p, LP.qLim (Dc (yOf p)) z ∈ Dom.tree.puncturedNorm i := fun z hz => by
        have hbr : (LP.qLim (Dc (yOf p)) z).1 = c :=
          (LP.qLim_branch_const (Dc (yOf p)) (hKU_r p hp hz)).trans (congrArg Prod.fst (hq0 (yOf p) hy))
        have hWmem : (LP.qLim (Dc (yOf p)) z).2 ∈ W := hWcb (yOf p) hy z
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr₀ (yOf p) hy])
            (hKU_sub p hp hz)))
        have h1 := (Dom.tree.mem_cylinderDomain_iff i c hc (LP.qLim (Dc (yOf p)) z).2).mp (hW_sub hWmem)
        rwa [← hbr] at h1
      exact LS.φ_mono.tendsto_atTop.eventually
        (LP.eventually_piece_and_cyl_on_compact (Dc (yOf p)) (hKU_comp p hp) (hKU_r p hp) hKp
          (lt_min (by norm_num) (half_pos hh_pos)))
    have hdisj_all : ∀ᶠ k in atTop, ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' →
        Disjoint ((Dc (yOf p)).lam (LP.b (LS.φ k)) '' KU p)
          ((Dc (yOf p')).lam (LP.b (LS.φ k)) '' KU p') := by
      rw [eventually_all_finset]; intro p hp
      rw [eventually_all_finset]; intro p' hp'
      by_cases hne : p = p'
      · exact Eventually.of_forall fun _ h => absurd hne h
      have hd0 : Disjoint ((Dc (yOf p)).lam LP.b0 '' KU p) ((Dc (yOf p')).lam LP.b0 '' KU p') := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, ⟨w₁, hw₁, rfl⟩, rfl⟩ ⟨z₂, ⟨w₂, hw₂, rfl⟩, heq⟩
        have hw₁Ω := hSqΩ p hp (hSqO_sub_Sq p (hKF_sub_SqO p hw₁))
        have hw₂Ω := hSqΩ p' hp' (hSqO_sub_Sq p' (hKF_sub_SqO p' hw₂))
        have h1 := ((Dc (yOf p)).eq_lam LP.b0 (Dc (yOf p)).mem_V _ hw₁Ω.1.2).2
        have h2 := ((Dc (yOf p')).eq_lam LP.b0 (Dc (yOf p')).mem_V _ hw₂Ω.1.2).2
        rw [h1, h2] at heq
        have hlift_eq : liftC Dom.tree i w₁ = liftC Dom.tree i w₂ := by
          have := congrArg (Prod.snd ∘ Dom.L_lim.presentation.normal ∘ LP.e0.lift) heq
          simpa [emb] using this.symm
        have hw_eq := hlift_inj w₁ w₂ hw₁Ω.1.1.2.1.le hw₂Ω.1.1.2.1.le hlift_eq
        exact Set.disjoint_left.1 (hSqO_disj p p' hne) (hKF_sub_SqO p hw₁)
          (hw_eq ▸ hKF_sub_SqO p' hw₂)
      filter_upwards [eventually_disjoint_discs (Dc (yOf p)) (Dc (yOf p'))
        (LP.b_tendsto.comp LS.φ_mono.tendsto_atTop) (hKU_comp p hp) (hKU_comp p' hp')
        (hKU_r p hp) (hKU_r p' hp') hd0] with k hk _
      exact hk
    filter_upwards [hcyl_all, hdisj_all] with k hck hdk
    have hterm : ∀ p ∈ I, GW.localEnergy GT.J_big (LS.discSeq (Dc (yOf p)) k) (Q p) ≤
        ENNReal.ofReal GT.C_upper *
          (floerEnergyOn σ (LP.rep (LS.φ k)).toData (LP.qSeq (Dc (yOf p)) (LS.φ k) '' KU p) +
            ENNReal.ofReal ((2 * h) ^ 2)) := by
      intro p hp
      by_cases hUempty : U p = ∅
      · have hQe' : Q p = ∅ := subset_eq_empty (hQU p hp) hUempty
        rw [hQe']; simp [GW.localEnergy]
      obtain ⟨z_ex, hz_ex⟩ := nonempty_iff_ne_empty.2 hUempty
      have hbV := (hck p hp).1
      have hpiece0 : (LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) 0).1 =
          Dom.pieceIdx (LP.ρ (LS.φ k)) i := by
        have h1 := (hck p hp).2 z_ex (hUKU p hp hz_ex)
        rw [LP.qSeq_branch_const (Dc (yOf p)) hbV (hKU_r p hp (hUKU p hp hz_ex))] at h1
        exact h1.2.1
      have hy := hyOfK p hp
      have hshift : ∀ z ∈ U p, |((LP.rep (LS.φ k)).tree.cylinder
          ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
          (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
          (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i)| < 1 := by
        intro z hz
        have hzK := hUKU p hp hz
        have h1 := lt_of_lt_of_le ((hck p hp).2 z hzK).2.2.2 (min_le_left _ _)
        have hbr : (LP.qLim (Dc (yOf p)) z).1 = c :=
          (LP.qLim_branch_const (Dc (yOf p)) (hKU_r p hp hzK)).trans (congrArg Prod.fst (hq0 (yOf p) hy))
        have h2 := hW_s (LP.qLim (Dc (yOf p)) z).2 (hWcb (yOf p) hy z
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr₀ (yOf p) hy])
            (hKU_sub p hp hzK))))
        rw [hbr] at h1
        have htri := abs_sub_le
          (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
            (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i)
          (Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2).2 s₀
        have hsub_eq : ((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
            (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
            (s₀ + Dom.sShift (LP.ρ (LS.φ k)) i) =
            (((LP.rep (LS.φ k)).tree.cylinder
            ((LP.rep (LS.φ k)).tree.pieceOf (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1)
            (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
            Dom.sShift (LP.ρ (LS.φ k)) i) - s₀ := by ring
        rw [hsub_eq]; linarith
      obtain ⟨-, hup⟩ := LS.hol_and_energy_on_open (Dc (yOf p)) hbV (hU_open p hp)
        ((hUKU p hp).trans (hKU_r p hp))
        (fun z hz => ((hck p hp).2 z (hUKU p hp hz)).1) hpiece0 hshift
      have hbox : (LP.qSeq (Dc (yOf p)) (LS.φ k) 0).1 =
          (LP.rep (LS.φ k)).tree.main (Dom.pieceIdx (LP.ρ (LS.φ k)) i) →
          ∀ z ∈ U p,
            dist ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).1
              ((wC p).im : AN.AngleCircle) < h ∧
            |((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
              ((wC p).re + Dom.sShift (LP.ρ (LS.φ k)) i)| < h := by
        intro _ z hz
        have hzK := hUKU p hp hz
        have hinfo := (hck p hp).2 z hzK
        have hbr : (LP.qLim (Dc (yOf p)) z).1 = c :=
          (LP.qLim_branch_const (Dc (yOf p)) (hKU_r p hp hzK)).trans (congrArg Prod.fst (hq0 (yOf p) hy))
        have hdt := lt_of_lt_of_le hinfo.2.2.1 (min_le_right _ _)
        have hds := lt_of_lt_of_le hinfo.2.2.2 (min_le_right _ _)
        rw [hinfo.2.1, hbr] at hdt hds
        have hrad_le : radU ≤ h / 2 := by dsimp only [radU]; nlinarith
        refine ⟨?_, ?_⟩
        · linarith [dist_triangle ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
            (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).1
            (Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2).1 ((wC p).im : AN.AngleCircle),
            hz.2.1]
        · have htri := abs_sub_le
            (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
              Dom.sShift (LP.ρ (LS.φ k)) i)
            (Dom.tree.cylinder i c (LP.qLim (Dc (yOf p)) z).2).2 (wC p).re
          have heq : ((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
              ((wC p).re + Dom.sShift (LP.ρ (LS.φ k)) i) =
              (((LP.rep (LS.φ k)).tree.cylinder (Dom.pieceIdx (LP.ρ (LS.φ k)) i)
              (LP.qSeq (Dc (yOf p)) (LS.φ k) z).1 (LP.qSeq (Dc (yOf p)) (LS.φ k) z).2).2 -
              Dom.sShift (LP.ρ (LS.φ k)) i) - (wC p).re := by ring
          rw [heq]; linarith [hz.2.2]
      refine le_trans (lintegral_mono_set (hQU p hp)) ?_
      refine le_trans (hup _ _ h hh_pos hh_lt hbox) ?_
      exact mul_le_mul_left' (add_le_add_right (floerEnergyOn_mono _ (image_subset _ (hUKU p hp))) _) _
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_left' (add_le_add ?_ ?_) _
    · have hAdisj : (I : Set (Fin M × Fin M)).PairwiseDisjoint
          (fun p => LP.qSeq (Dc (yOf p)) (LS.φ k) '' KU p) := by
        intro p hp p' hp' hne
        show Disjoint (LP.qSeq (Dc (yOf p)) (LS.φ k) '' KU p) (LP.qSeq (Dc (yOf p')) (LS.φ k) '' KU p')
        have hinj : Function.Injective (fun w => (S.L (LP.sub (LS.φ k))).presentation.normal ((LP.e (LS.φ k)).lift w)) :=
          (S.L (LP.sub (LS.φ k))).presentation.normal.injective.comp (LP.e (LS.φ k)).lift.injective
        have e : ∀ p, LP.qSeq (Dc (yOf p)) (LS.φ k) '' KU p =
            (fun w => (S.L (LP.sub (LS.φ k))).presentation.normal ((LP.e (LS.φ k)).lift w)) ''
              ((Dc (yOf p)).lam (LP.b (LS.φ k)) '' KU p) := fun p => by
          ext q; simp only [Set.mem_image, LimPatch.qSeq]
          exact ⟨fun ⟨z, hz, hq⟩ => ⟨(Dc (yOf p)).lam (LP.b (LS.φ k)) z, ⟨z, hz, rfl⟩, hq⟩,
            fun ⟨_, ⟨z, hz, rfl⟩, hq⟩ => ⟨z, hz, hq⟩⟩
        rw [e, e]
        exact (Set.disjoint_image_iff hinj).2 (hdk p hp p' hp' hne)
      haveI : T2Space (LP.rep (LS.φ k)).tree.Preimage :=
        @Prod.t2Space _ _ _ _ inferInstance AN.riemannSphereSurface.hausdorff
      have hAclosed : ∀ p ∈ I, IsClosed (LP.qSeq (Dc (yOf p)) (LS.φ k) '' KU p) := fun p hp =>
        ((hKU_comp p hp).image_of_continuousOn
          ((LP.qSeq_contOn (Dc (yOf p)) (hck p hp).1).mono (hKU_r p hp))).isClosed
      exact (sum_floerEnergyOn_le _ I _ hAdisj hAclosed).trans (hEmax _ _)
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (I.card : ℝ) ≤ (M : ℝ) ^ 2 := by
        have h1 : I.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_le_univ I
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
        have h2 : (I.card : ℝ) ≤ ((M * M : ℕ) : ℝ) := by exact_mod_cast h1
        simpa [sq] using h2
      have hcalc : (M : ℝ) ^ 2 * (2 * h) ^ 2 = 16 * δ ^ 2 := by
        dsimp only [h]; field_simp; ring
      nlinarith [sq_nonneg (2 * h)]
  -- Pass m_idx → ∞ to cover SqO p, then use measure-zero boundary to cover Sq p ⊇ K
  let ν : Measure ℂ := volume.withDensity fun w =>
    ENNReal.ofReal (GW.energyDensity GT.J_big (LS.lift ∘ liftC Dom.tree i) w)
  have hν : ∀ s, MeasurableSet s → GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) s = ν s :=
    fun s hs => (withDensity_apply _ hs).symm
  have hSqO_sum : ∑ p ∈ I, GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (SqO p) ≤ Ctot := by
    let Fn : (Fin M × Fin M) → ℕ → Set ℂ := fun p m_idx =>
      let α : ℝ := 1 / ((m_idx : ℝ) + 5)
      {w : ℂ | xL p + 2 * α * h ≤ w.re ∧ w.re ≤ xR p - 2 * α * h ∧
        yL p + 2 * α * h ≤ w.im ∧ w.im ≤ yR p - 2 * α * h}
    have hmono : ∀ p, Monotone (Fn p) := fun p a b hab w hw => by
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hα : 1 / ((b : ℝ) + 5) ≤ 1 / ((a : ℝ) + 5) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact ⟨by nlinarith [hw.1], by nlinarith [hw.2.1], by nlinarith [hw.2.2.1], by nlinarith [hw.2.2.2]⟩
    have hunion : ∀ p, ⋃ m_idx, Fn p m_idx = SqO p := fun p => by
      refine Subset.antisymm (iUnion_subset fun m_idx w hw => by
        dsimp only [Fn, mem_setOf_eq] at hw
        have hαh : (0 : ℝ) < 2 * (1 / ((m_idx : ℝ) + 5)) * h := by positivity
        exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ hαh) hw.1,
          lt_of_le_of_lt hw.2.1 (sub_lt_self _ hαh),
          lt_of_lt_of_le (lt_add_of_pos_right _ hαh) hw.2.2.1,
          lt_of_le_of_lt hw.2.2.2 (sub_lt_self _ hαh)⟩)
        fun w hw => by
          have hg : 0 < min (min (w.re - xL p) (xR p - w.re)) (min (w.im - yL p) (yR p - w.im)) :=
            lt_min (lt_min (by linarith [hw.1]) (by linarith [hw.2.1]))
              (lt_min (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2]))
          obtain ⟨m_idx, hm⟩ := exists_nat_gt (2 * h / min (min (w.re - xL p) (xR p - w.re))
            (min (w.im - yL p) (yR p - w.im)))
          have hle : 2 * (1 / ((m_idx : ℝ) + 5)) * h ≤
              min (min (w.re - xL p) (xR p - w.re)) (min (w.im - yL p) (yR p - w.im)) := by
            rw [div_lt_iff₀ hg] at hm
            have h1 : 2 * (1 / ((m_idx : ℝ) + 5)) * h = 2 * h / ((m_idx : ℝ) + 5) := by ring
            rw [h1, div_le_iff₀ (by positivity)]
            nlinarith
          have h1 := le_trans hle (min_le_left _ _)
          have h2 := le_trans hle (min_le_right _ _)
          exact mem_iUnion.2 ⟨m_idx, by linarith [le_trans h1 (min_le_left _ _)],
            by linarith [le_trans h1 (min_le_right _ _)],
            by linarith [le_trans h2 (min_le_left _ _)],
            by linarith [le_trans h2 (min_le_right _ _)]⟩
    have hSqO_open : ∀ p, IsOpen (SqO p) := fun p =>
      (isOpen_Ioi.preimage Complex.continuous_re).inter
        ((isOpen_Iio.preimage Complex.continuous_re).inter
          ((isOpen_Ioi.preimage Complex.continuous_im).inter
            (isOpen_Iio.preimage Complex.continuous_im)))
    have hFn_meas : ∀ p m_idx, MeasurableSet (Fn p m_idx) := fun p m_idx => by
      have h1 : IsClosed (Fn p m_idx) :=
        (isClosed_Ici.preimage Complex.continuous_re).inter
          ((isClosed_Iic.preimage Complex.continuous_re).inter
            ((isClosed_Ici.preimage Complex.continuous_im).inter
              (isClosed_Iic.preimage Complex.continuous_im)))
      exact h1.measurableSet
    have hlim_sq : ∀ p, Tendsto (fun m_idx => GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (Fn p m_idx))
        atTop (𝓝 (GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (SqO p))) := fun p => by
      have h1 := tendsto_measure_iUnion_atTop (μ := ν) (hmono p)
      rw [hunion p] at h1
      rw [hν _ (hSqO_open p).measurableSet]
      exact h1.congr fun m_idx => (hν _ (hFn_meas p m_idx)).symm
    exact le_of_tendsto (tendsto_finset_sum I fun p _ => hlim_sq p) (Eventually.of_forall hsum_F)
  have hSq_eq : ∀ p, GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (Sq p) =
      GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (SqO p) := fun p => by
    unfold GW.localEnergy
    refine setLIntegral_congr ?_
    have hnull : volume (Sq p \ SqO p) = 0 := volume_rect_boundary_zero (xL p) (xR p) (yL p) (yR p)
    have hsub : SqO p ⊆ Sq p := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    exact (ae_eq_set.2 ⟨hnull, by rw [diff_eq_empty.2 hsub, measure_empty]⟩)
  have hKcover : K ⊆ ⋃ p ∈ I, Sq p := by
    intro w hwK
    obtain ⟨hre, him, _⟩ := hKbox w hwK
    have hre1 : 0 ≤ (w.re - (w₀.re - δ)) / h := by
      have := (abs_lt.1 hre).1; exact div_nonneg (by linarith) hh_pos.le
    have hre2 : (w.re - (w₀.re - δ)) / h < (M : ℝ) := by
      have := (abs_lt.1 hre).2
      rw [div_lt_iff₀ hh_pos]; dsimp only [h]; field_simp; linarith
    have him1 : 0 ≤ (w.im - (w₀.im - δ)) / h := by
      have := (abs_lt.1 him).1; exact div_nonneg (by linarith) hh_pos.le
    have him2 : (w.im - (w₀.im - δ)) / h < (M : ℝ) := by
      have := (abs_lt.1 him).2
      rw [div_lt_iff₀ hh_pos]; dsimp only [h]; field_simp; linarith
    let a : ℕ := Nat.floor ((w.re - (w₀.re - δ)) / h)
    let b : ℕ := Nat.floor ((w.im - (w₀.im - δ)) / h)
    have ha : a < M := (Nat.floor_lt hre1).2 hre2
    have hb : b < M := (Nat.floor_lt him1).2 him2
    let p : Fin M × Fin M := (⟨a, ha⟩, ⟨b, hb⟩)
    have hwSq : w ∈ Sq p := by
      have ha1 : (a : ℝ) ≤ (w.re - (w₀.re - δ)) / h := Nat.floor_le hre1
      have ha2 : (w.re - (w₀.re - δ)) / h < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb1 : (b : ℝ) ≤ (w.im - (w₀.im - δ)) / h := Nat.floor_le him1
      have hb2 : (w.im - (w₀.im - δ)) / h < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hh_pos] at ha1 hb1
      rw [div_lt_iff₀ hh_pos] at ha2 hb2
      refine ⟨by dsimp only [xL, p]; linarith, by dsimp only [xR, p]; linarith,
        by dsimp only [yL, p]; linarith, by dsimp only [yR, p]; linarith⟩
    exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ p, ⟨w, hwSq, hwK⟩⟩) hwSq
  refine le_trans (lintegral_mono_set hKcover) (le_trans (lintegral_finset_cover_le I Sq _) ?_)
  change ∑ p ∈ I, GW.localEnergy GT.J_big (LS.lift ∘ liftC Dom.tree i) (Sq p) ≤ Ctot
  rw [Finset.sum_congr rfl fun p _ => hSq_eq p]
  exact hSqO_sum

end LiftSlice

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
