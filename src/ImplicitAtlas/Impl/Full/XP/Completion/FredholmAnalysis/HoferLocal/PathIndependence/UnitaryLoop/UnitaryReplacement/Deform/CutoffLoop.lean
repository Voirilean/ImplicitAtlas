import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.CutoffLoopHelpers

/-!
# Step 3: Parametrized 2D cutoff deformation of a constant-path Floer stage loop
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal unitInterval

variable {T : FloerTarget}

private lemma isCompact_closure_ball' (x : PlaneCoord) (r : ℝ) :
    IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

private theorem chartSobolevENorm_congr_ae' {U : Set PlaneCoord} {k : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  simp only [chartSobolevENorm, chartSobolevNormPow]
  congr 1
  refine iInf_congr fun G => iInf_congr_Prop ?_ fun _ => rfl
  exact forall₂_congr fun ab _ => and_congr_left fun _ =>
    chartWeakDerivWord_congr U (chartDirectionWord ab) h (G ab)

private theorem contDiffOn_of_prod_model {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} {W : Set (A × B)}
    (hf : ContMDiffOn (𝓘(ℝ, A).prod 𝓘(ℝ, B)) 𝓘(ℝ, C) ∞ f W) :
    ContDiffOn ℝ ∞ f W := by
  have hrange : range (𝓘(ℝ, A).prod 𝓘(ℝ, B)) = univ := by
    ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
  have h2 := (contMDiffOn_iff.1 hf).2 (0, 0) 0
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, hrange, Function.comp_def] using h2

private theorem chartSobolevENorm_const_le {U : Set PlaneCoord} (_hU : IsOpen U)
    (_hUc : IsCompact (closure U)) (k : ℕ) (c : ℝ) :
    chartSobolevENorm U k 2 (fun _ : PlaneCoord => c) ≤
      ENNReal.ofReal |c| * chartSobolevENorm U k 2 (fun _ : PlaneCoord => (1 : ℝ)) := by
  by_cases hc : c = 0
  · subst hc
    have h0 : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (0 : ℝ)) = 0 := by
      have hjet : HasChartWeakJet U k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
        fun ab _ => ⟨FloerEndMap.Topo.word_zero U _, Memℒp.zero⟩
      have hle := FloerEndMap.Tube.enorm_le_jet hjet
      have hpow0 : chartJetNormPow U k 2 (fun _ _ => 0) = 0 := by
        unfold chartJetNormPow; simp
      rw [hpow0, ENNReal.zero_rpow_of_pos (by norm_num)] at hle
      exact le_antisymm hle (zero_le _)
    rw [h0]; exact zero_le _
  · have hpow_le : ∀ G' : ℕ × ℕ → PlaneCoord → ℝ,
        HasChartWeakJet U k 2 (fun _ : PlaneCoord => (1 : ℝ)) G' →
        chartSobolevNormPow U k 2 (fun _ : PlaneCoord => c) ≤
          ENNReal.ofReal (|c| ^ 2) * chartJetNormPow U k 2 G' := by
      intro G' hG'
      have hGc' : HasChartWeakJet U k 2 (fun _ : PlaneCoord => c) (fun ab y => c * G' ab y) := by
        intro ab hab
        have hword : ∀ (w : List PlaneCoord) (u g : PlaneCoord → ℝ),
            chartWeakDerivWord U w u g →
            chartWeakDerivWord U w (fun y => c * u y) (fun y => c * g y) := by
          intro w
          induction w with
          | nil => intro u g h; filter_upwards [h] with y hy; simp [hy]
          | cons v w ih =>
            intro u g ⟨hmid, hw, hd⟩
            refine ⟨fun y => c * hmid y, ih u hmid hw,
              fun x hx => let ⟨s, hs, hi⟩ := hd.1 x hx; ⟨s, hs, hi.const_mul c⟩,
              fun x hx => let ⟨s, hs, hi⟩ := hd.2.1 x hx; ⟨s, hs, hi.const_mul c⟩, fun φ hφ => ?_⟩
            have ha : (fun x => c * hmid x * fderiv ℝ φ x v) = fun x => c * (hmid x * fderiv ℝ φ x v) := by ext x; ring
            have hb : (fun x => c * g x * φ x) = fun x => c * (g x * φ x) := by ext x; ring
            rw [ha, hb, integral_mul_left, integral_mul_left, hd.2.2 φ hφ, mul_neg]
        have hsm : (fun _ : PlaneCoord => c) = fun _ => c * (1 : ℝ) := by funext _; ring
        rw [hsm]
        exact ⟨hword _ _ _ (hG' ab hab).1, (hG' ab hab).2.const_mul c⟩
      refine (iInf₂_le (fun ab y => c * G' ab y) hGc').trans ?_
      rw [FloerEndMap.Tube.jetPow_eq, FloerEndMap.Tube.jetPow_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, sq_abs]
    have hinf : chartSobolevNormPow U k 2 (fun _ : PlaneCoord => c) ≤
        ENNReal.ofReal (|c| ^ 2) * chartSobolevNormPow U k 2 (fun _ : PlaneCoord => (1 : ℝ)) := by
      have hc2_pos : 0 < |c| ^ 2 := sq_pos_of_pos (abs_pos.2 hc)
      have hc2_ne0 : ENNReal.ofReal (|c| ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hc2_pos).ne'
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc2_ne0) (Or.inl ENNReal.ofReal_ne_top)]
      refine le_iInf fun G' => le_iInf fun hG' => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc2_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hpow_le G' hG'
    unfold chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    calc chartSobolevNormPow U k 2 (fun _ : PlaneCoord => c) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (|c| ^ 2) * chartSobolevNormPow U k 2 (fun _ : PlaneCoord => (1 : ℝ))) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hinf (by norm_num)
      _ = ENNReal.ofReal (|c| ^ 2) ^ (1 / (2 : ℝ)) *
            chartSobolevNormPow U k 2 (fun _ : PlaneCoord => (1 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal |c| * chartSobolevNormPow U k 2 (fun _ : PlaneCoord => (1 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (abs_nonneg c)]

private theorem refl_involutive' (y : PlaneCoord) :
    FloerBridge.reflIso false (FloerBridge.reflIso false y) = y := by
  ext j; fin_cases j <;> simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]

private theorem isChartSobolev_reflect' {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (FloerBridge.reflIso false ⁻¹' U) k 2 f) :
    IsChartSobolev U k 2 (fun y => f (FloerBridge.reflIso false y)) := by
  obtain ⟨G, hG⟩ := hf
  have hU' : IsOpen (FloerBridge.reflIso false ⁻¹' U) :=
    hU.preimage (FloerBridge.reflIso false).continuous
  have hpre : FloerBridge.reflIso false ⁻¹' (FloerBridge.reflIso false ⁻¹' U) = U := by
    ext y; simp [refl_involutive']
  have hstep : ∀ ab ∈ chartMultiIndices k,
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivWord U (chartDirectionWord ab)
          (fun y => f (FloerBridge.reflIso false y))
          (fun y => τ * G ab (FloerBridge.reflIso false y)) := fun ab hab => by
    obtain ⟨τ, hτ, hw⟩ := FloerBridge.word_reflect false hU' ab f (G ab) (hG ab hab).1
    rw [hpre] at hw; exact ⟨τ, hτ, hw⟩
  choose τ hτ using hstep
  refine ⟨fun ab y => if hab : ab ∈ chartMultiIndices k then
      τ ab hab * G ab (FloerBridge.reflIso false y) else 0, fun ab hab => ?_⟩
  simp only [dif_pos hab]
  refine ⟨(hτ ab hab).2, ?_⟩
  have hmp_res : MeasurePreserving (FloerBridge.reflIso false) (volume.restrict U)
      (volume.restrict (FloerBridge.reflIso false ⁻¹' U)) := by
    have h1 := (FloerBridge.reflIso false).measurePreserving.restrict_preimage hU'.measurableSet
    rwa [hpre] at h1
  exact ((hG ab hab).2.comp_measurePreserving hmp_res).const_mul (τ ab hab)

private theorem chartSobolevENorm_reflect_le' {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ}
    (_hf : IsChartSobolev (FloerBridge.reflIso false ⁻¹' U) k 2 f) :
    chartSobolevENorm U k 2 (fun y => f (FloerBridge.reflIso false y)) ≤
      chartSobolevENorm (FloerBridge.reflIso false ⁻¹' U) k 2 f := by
  have hU' : IsOpen (FloerBridge.reflIso false ⁻¹' U) :=
    hU.preimage (FloerBridge.reflIso false).continuous
  have hpre : FloerBridge.reflIso false ⁻¹' (FloerBridge.reflIso false ⁻¹' U) = U := by
    ext y; simp [refl_involutive']
  have hmp_res : MeasurePreserving (FloerBridge.reflIso false) (volume.restrict U)
      (volume.restrict (FloerBridge.reflIso false ⁻¹' U)) := by
    have h1 := (FloerBridge.reflIso false).measurePreserving.restrict_preimage hU'.measurableSet
    rwa [hpre] at h1
  unfold chartSobolevENorm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  unfold chartSobolevNormPow
  refine le_iInf fun G => le_iInf fun hG => ?_
  have hstep : ∀ ab ∈ chartMultiIndices k,
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivWord U (chartDirectionWord ab)
          (fun y => f (FloerBridge.reflIso false y))
          (fun y => τ * G ab (FloerBridge.reflIso false y)) := fun ab hab => by
    obtain ⟨τ, hτ, hw⟩ := FloerBridge.word_reflect false hU' ab f (G ab) (hG ab hab).1
    rw [hpre] at hw; exact ⟨τ, hτ, hw⟩
  choose τ hτ using hstep
  let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
    if hab : ab ∈ chartMultiIndices k then τ ab hab * G ab (FloerBridge.reflIso false y) else 0
  have hG' : HasChartWeakJet U k 2 (fun y => f (FloerBridge.reflIso false y)) G' := by
    intro ab hab
    simp only [G', dif_pos hab]
    exact ⟨(hτ ab hab).2, ((hG ab hab).2.comp_measurePreserving hmp_res).const_mul (τ ab hab)⟩
  refine (iInf₂_le G' hG').trans_eq ?_
  rw [FloerEndMap.Tube.jetPow_eq, FloerEndMap.Tube.jetPow_eq]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsq : ∀ y, (G' ab y) ^ 2 = (G ab (FloerBridge.reflIso false y)) ^ 2 := fun y => by
    simp only [G', dif_pos hab, mul_pow, (hτ ab hab).1, one_mul]
  have hfun : (fun y => ENNReal.ofReal ((G' ab y) ^ 2)) =
      fun y => ENNReal.ofReal ((G ab (FloerBridge.reflIso false y)) ^ 2) := by
    ext y; simp [hsq y]
  rw [hfun]
  exact hmp_res.lintegral_comp_emb (FloerBridge.reflIso false).toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal ((G ab z) ^ 2))

/-! ### Parametrized cutoff context and modular helpers -/

private def cutoffChi (L r : ℝ) : ℝ := Real.smoothTransition (r - L)

private lemma cutoffChi_contDiff (L : ℝ) : ContDiff ℝ ∞ (cutoffChi L) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma cutoffChi_01 (L r : ℝ) : 0 ≤ cutoffChi L r ∧ cutoffChi L r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma cutoffChi_zero {L r : ℝ} (hr : r ≤ L) : cutoffChi L r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoffChi_one {L r : ℝ} (hr : L + 1 ≤ r) : cutoffChi L r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private structure CutoffData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R) where
  hk4 : 4 ≤ k
  hδ0 : 0 ≤ δ
  hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
    (FloerStage.standard T p q k δ R) γ
  A : ∀ b : Bool, FloerTube (floerOrbitAt p q b)
  ρ : Bool → ℝ
  hρ_pos : ∀ b, 0 < ρ b
  hρ_dom : ∀ b (t : FloerTime) (v : Fin (A b).n → ℝ), ‖v‖ ≤ ρ b → v ∈ (A b).dom t
  L : ℝ
  hL_ge2 : 2 ≤ L
  hL_unif : ∀ (b : Bool) (s : unitInterval),
    (γ s).map.inTube b (A b) (L - 1) ∧
    FloerTailBound k δ (L - 1) ((γ s).map.logAt b (A b)) ⊤ ∧
    ∀ y : PlaneCoord, L - 1 ≤ y 1 → ‖(γ s).map.logAt b (A b) y‖ ≤ ρ b / 2

private def cutoffRaw {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) (z : FloerTime × ℝ) : T.M :=
  if D.L ≤ z.2 then
    (D.A true).exp z.1 ((1 - (r : ℝ) * cutoffChi D.L z.2) • (D.A true).log z.1 ((γ s).map.u z))
  else if z.2 ≤ -D.L then
    (D.A false).exp z.1 ((1 - (r : ℝ) * cutoffChi D.L (-z.2)) • (D.A false).log z.1 ((γ s).map.u z))
  else
    (γ s).map.u z

private lemma cutoffData_in_u {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (s : unitInterval) (t : FloerTime) (x : ℝ) (hx : D.L - 1 ≤ x) :
    (γ s).map.u (t, if b then x else -x) ∈ (D.A b).image t ∧
    ‖(D.A b).log t ((γ s).map.u (t, if b then x else -x))‖ ≤ D.ρ b / 2 := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    let y : PlaneCoord := FloerEndMap.Tube.pt t₀ x
    have hy0 : (y 0 : FloerTime) = (t₀ : FloerTime) := by simp [y, FloerEndMap.Tube.pt_zero]
    have hy1 : y 1 = x := by simp [y, FloerEndMap.Tube.pt_one]
    have h1 := (D.hL_unif b s).1 y (by rw [hy1]; exact hx)
    have h2 := (D.hL_unif b s).2.2 y (by rw [hy1]; exact hx)
    refine ⟨?_, ?_⟩
    · simpa only [FloerCylinderMap.outward, hy0, hy1] using h1
    · simpa only [FloerCylinderMap.logAt, FloerCylinderMap.outward, hy0, hy1] using h2

private lemma cutoffRaw_dom {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) (t : FloerTime) (x : ℝ) (hx : D.L - 1 ≤ x) :
    (1 - (r : ℝ) * cutoffChi D.L x) • (D.A b).log t ((γ s).map.u (t, if b then x else -x)) ∈ (D.A b).dom t := by
  refine D.hρ_dom b t _ ?_
  have hcoeff : |1 - (r : ℝ) * cutoffChi D.L x| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [r.2.1, r.2.2, (cutoffChi_01 D.L x).1, (cutoffChi_01 D.L x).2]
  rw [norm_smul, Real.norm_eq_abs]
  calc |1 - (r : ℝ) * cutoffChi D.L x| * ‖(D.A b).log t _‖
      ≤ 1 * (D.ρ b / 2) := mul_le_mul hcoeff (cutoffData_in_u D b s t x hx).2 (norm_nonneg _) zero_le_one
    _ ≤ D.ρ b := by linarith [D.hρ_pos b]

private lemma cutoffRaw_pos {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) (t : FloerTime) (x : ℝ) (hx : D.L - 1 ≤ x) :
    cutoffRaw D r s (t, x) =
      (D.A true).exp t ((1 - (r : ℝ) * cutoffChi D.L x) • (D.A true).log t ((γ s).map.u (t, x))) := by
  dsimp only [cutoffRaw]
  by_cases h1 : D.L ≤ x
  · rw [if_pos h1]
  · have h2 : ¬(x ≤ -D.L) := by linarith [D.hL_ge2]
    rw [if_neg h1, if_neg h2, cutoffChi_zero (by linarith), mul_zero, sub_zero, one_smul]
    exact ((D.A true).exp_log t _ (cutoffData_in_u D true s t x hx).1).2.symm

private lemma cutoffRaw_neg {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) (t : FloerTime) (x : ℝ) (hx : x ≤ -(D.L - 1)) :
    cutoffRaw D r s (t, x) =
      (D.A false).exp t ((1 - (r : ℝ) * cutoffChi D.L (-x)) • (D.A false).log t ((γ s).map.u (t, x))) := by
  dsimp only [cutoffRaw]
  have h1 : ¬(D.L ≤ x) := by linarith [D.hL_ge2]
  rw [if_neg h1]
  by_cases h2 : x ≤ -D.L
  · rw [if_pos h2]
  · rw [if_neg h2, cutoffChi_zero (by linarith), mul_zero, sub_zero, one_smul]
    have hin := (cutoffData_in_u D false s t (-x) (by linarith)).1
    simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hin
    exact ((D.A false).exp_log t _ hin).2.symm

private lemma cutoffRaw_cont {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ) :
    Continuous (fun z : (unitInterval × unitInterval) × (FloerTime × ℝ) => cutoffRaw D z.1.1 z.1.2 z.2) := by
  letI := T.σ.manifold
  let qmap : (unitInterval × unitInterval) × (ℝ × ℝ) → (unitInterval × unitInterval) × (FloerTime × ℝ) :=
    fun w => (w.1, ((w.2.1 : FloerTime), w.2.2))
  have hq : Topology.IsQuotientMap qmap := by
    have h1_open : IsOpenMap (fun t : ℝ => (t : FloerTime)) := QuotientAddGroup.isOpenMap_coe
    have h1_surj : Function.Surjective (fun t : ℝ => (t : FloerTime)) := QuotientAddGroup.mk_surjective
    have h1_cont : Continuous (fun t : ℝ => (t : FloerTime)) := continuous_quot_mk
    exact (IsOpenMap.id.prodMap (h1_open.prodMap IsOpenMap.id)).isQuotientMap
      (continuous_id.prodMap (h1_cont.prodMap continuous_id))
      (Function.surjective_id.prodMap (h1_surj.prodMap Function.surjective_id))
  rw [hq.continuous_iff]
  change Continuous (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
    cutoffRaw D w.1.1 w.1.2 ((w.2.1 : FloerTime), w.2.2))
  have hu_c : Continuous (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
      (γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2)) :=
    (continuous_loop_u γ D.hγ).comp
      ((continuous_snd.comp continuous_fst).prod_mk
        ((QuotientAddGroup.continuous_mk.comp (continuous_fst.comp continuous_snd)).prod_mk
          (continuous_snd.comp continuous_snd)))
  have hpos_c : ContinuousOn (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
      (D.A true).exp (w.2.1 : FloerTime)
        ((1 - (w.1.1 : ℝ) * cutoffChi D.L w.2.2) • (D.A true).log (w.2.1 : FloerTime)
          ((γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2)))) {w | D.L ≤ w.2.2} := by
    have hlog : ContinuousOn (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
        (D.A true).log (w.2.1 : FloerTime) ((γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2))) {w | D.L ≤ w.2.2} :=
      (D.A true).smoothLog.continuousOn.comp
        ((continuous_fst.comp continuous_snd).prod_mk hu_c).continuousOn
        fun w hw => (cutoffData_in_u D true w.1.2 _ _ (by linarith [mem_setOf.1 hw])).1
    have hsc : Continuous (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
        1 - (w.1.1 : ℝ) * cutoffChi D.L w.2.2) :=
      continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        ((cutoffChi_contDiff D.L).continuous.comp (continuous_snd.comp continuous_snd)))
    exact (D.A true).smoothExp.continuousOn.comp
      ((continuous_fst.comp continuous_snd).continuousOn.prod (hsc.continuousOn.smul hlog))
      fun w hw => cutoffRaw_dom D true w.1.1 w.1.2 _ _ (by linarith [mem_setOf.1 hw])
  have hneg_c : ContinuousOn (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
      (D.A false).exp (w.2.1 : FloerTime)
        ((1 - (w.1.1 : ℝ) * cutoffChi D.L (-w.2.2)) • (D.A false).log (w.2.1 : FloerTime)
          ((γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2)))) {w | w.2.2 ≤ -D.L} := by
    have hlog : ContinuousOn (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
        (D.A false).log (w.2.1 : FloerTime) ((γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2))) {w | w.2.2 ≤ -D.L} :=
      (D.A false).smoothLog.continuousOn.comp
        ((continuous_fst.comp continuous_snd).prod_mk hu_c).continuousOn
        fun w hw => by
          have hin := (cutoffData_in_u D false w.1.2 (w.2.1 : FloerTime) (-w.2.2) (by linarith [mem_setOf.1 hw])).1
          simpa using hin
    have hsc : Continuous (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
        1 - (w.1.1 : ℝ) * cutoffChi D.L (-w.2.2)) :=
      continuous_const.sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        ((cutoffChi_contDiff D.L).continuous.comp (continuous_snd.comp continuous_snd).neg))
    exact (D.A false).smoothExp.continuousOn.comp
      ((continuous_fst.comp continuous_snd).continuousOn.prod (hsc.continuousOn.smul hlog))
      fun w hw => by
        have hd := cutoffRaw_dom D false w.1.1 w.1.2 (w.2.1 : FloerTime) (-w.2.2) (by linarith [mem_setOf.1 hw])
        simpa using hd
  have hmid_c : Continuous (fun w : (unitInterval × unitInterval) × (ℝ × ℝ) =>
      if w.2.2 ≤ -D.L then
        (D.A false).exp (w.2.1 : FloerTime)
          ((1 - (w.1.1 : ℝ) * cutoffChi D.L (-w.2.2)) • (D.A false).log (w.2.1 : FloerTime)
            ((γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2)))
      else (γ w.1.2).map.u ((w.2.1 : FloerTime), w.2.2)) := by
    refine continuous_if_le (continuous_snd.comp continuous_snd) continuous_const hneg_c hu_c.continuousOn ?_
    intro w hw
    have hwx : -w.2.2 = D.L := by linarith
    rw [hwx, cutoffChi_zero le_rfl, mul_zero, sub_zero, one_smul]
    have hin := (cutoffData_in_u D false w.1.2 (w.2.1 : FloerTime) D.L (by linarith)).1
    have hnegL : -D.L = w.2.2 := by linarith
    simp only [Bool.false_eq_true, ↓reduceIte, hnegL] at hin
    exact ((D.A false).exp_log _ _ hin).2
  dsimp only [cutoffRaw]
  refine continuous_if_le continuous_const (continuous_snd.comp continuous_snd) hpos_c hmid_c.continuousOn ?_
  intro w hw
  have hwx : w.2.2 = D.L := hw.symm
  have hnot : ¬(w.2.2 ≤ -D.L) := by linarith [D.hL_ge2]
  rw [if_neg hnot, hwx, cutoffChi_zero le_rfl, mul_zero, sub_zero, one_smul]
  exact ((D.A true).exp_log _ _ (cutoffData_in_u D true w.1.2 _ D.L (by linarith)).1).2

private lemma cutoffRaw_tendsto_end {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) :
    TendstoLoopUniformly (fun z => cutoffRaw D r s (unitCircleToAngle.symm z.1, if b then z.2 else -z.2))
      (fun t => (floerOrbitAt p q b).loop (unitCircleToAngle.symm t)) atTop := by
  letI := T.σ.manifold
  intro W hW hWdiag
  have hang_cont : Continuous (fun t : ℝ => unitCircleToAngle (t : FloerTime)) := by
    have heq : (fun t : ℝ => unitCircleToAngle (t : FloerTime)) =
        fun t => ((2 * Real.pi * t : ℝ) : AngleCircle) := funext unitCircleToAngle_mk
    rw [heq]
    exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)
  have hOb : IsOpen {z : ℝ × (Fin (D.A b).n → ℝ) |
      z.2 ∈ (D.A b).dom (z.1 : FloerTime) ∧
        ((D.A b).exp (z.1 : FloerTime) z.2, unitCircleToAngle (z.1 : FloerTime)) ∈ W} :=
    ((D.A b).smoothExp.continuousOn.prod (hang_cont.comp continuous_fst).continuousOn).isOpen_inter_preimage
      (D.A b).openDom hW
  have hKsub : Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Fin (D.A b).n → ℝ)) ⊆
      {z : ℝ × (Fin (D.A b).n → ℝ) |
        z.2 ∈ (D.A b).dom (z.1 : FloerTime) ∧
          ((D.A b).exp (z.1 : FloerTime) z.2, unitCircleToAngle (z.1 : FloerTime)) ∈ W} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩; dsimp only at hv ⊢; rw [mem_singleton_iff.1 hv]
    refine ⟨(D.A b).zero _, ?_⟩
    rw [(D.A b).center]
    simpa only [AddEquiv.symm_apply_apply] using hWdiag (unitCircleToAngle (t : FloerTime))
  obtain ⟨η, hη, hthick⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hOb hKsub
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (FloerEndMap.Tube.logAt_small (⟨T, p, q, (γ s).path, (γ s).map, k, δ, (γ s).small⟩ : FloerCylinderInput)
      b (D.A b) (half_pos hη))
  rw [Filter.eventually_atTop]
  refine ⟨max N₁ D.L, fun x hx t => ?_⟩
  set θ : FloerTime := unitCircleToAngle.symm t
  obtain ⟨t', ht'0, ht'1, ht'eq⟩ : ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧ (t' : FloerTime) = θ := by
    induction θ using QuotientAddGroup.induction_on with
    | H r' => exact ⟨Int.fract r', Int.fract_nonneg r', (Int.fract_lt_one r').le, coe_fract_time r'⟩
  have hlog_sm : ‖(D.A b).log θ ((γ s).map.u (θ, if b then x else -x))‖ < η / 2 := by
    have h1 := hN₁ N₁ le_rfl (FloerEndMap.Tube.pt t' x)
      (by simp [FloerEndMap.Tube.pt_one]; exact (le_max_left _ _).trans hx)
    simpa [FloerCylinderMap.logAt, FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero,
      FloerEndMap.Tube.pt_one, ht'eq] using h1
  have hv_sm : ‖(1 - (r : ℝ) * cutoffChi D.L x) • (D.A b).log θ ((γ s).map.u (θ, if b then x else -x))‖ < η := by
    have hc : |1 - (r : ℝ) * cutoffChi D.L x| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [r.2.1, r.2.2, (cutoffChi_01 D.L x).1, (cutoffChi_01 D.L x).2]
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - (r : ℝ) * cutoffChi D.L x| * ‖(D.A b).log θ _‖ ≤ 1 * (η / 2) :=
          mul_le_mul hc hlog_sm.le (norm_nonneg _) zero_le_one
      _ < η := by linarith
  have hmem : (t', (1 - (r : ℝ) * cutoffChi D.L x) • (D.A b).log θ ((γ s).map.u (θ, if b then x else -x))) ∈
      thickening η (Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Fin (D.A b).n → ℝ))) := by
    rw [mem_thickening_iff]
    refine ⟨(t', 0), ⟨⟨ht'0, ht'1⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right]; exact max_lt hη hv_sm
  have hWmem := (hthick hmem).2
  dsimp only at hWmem
  rw [ht'eq, AddEquiv.apply_symm_apply] at hWmem
  cases b with
  | true =>
    change (cutoffRaw D r s (θ, x), t) ∈ W
    rw [cutoffRaw_pos D r s θ x (by linarith [(le_max_right N₁ D.L).trans hx])]
    exact hWmem
  | false =>
    change (cutoffRaw D r s (θ, -x), t) ∈ W
    rw [cutoffRaw_neg D r s θ (-x) (by linarith [(le_max_right N₁ D.L).trans hx]), neg_neg]
    exact hWmem

private def cutoffMap {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) : FloerCylinderMap T p q :=
  { u := ⟨cutoffRaw D r s, (cutoffRaw_cont D).comp ((continuous_const (y := (r, s))).prod_mk continuous_id)⟩
    positive := by simpa [floerOrbitAt] using cutoffRaw_tendsto_end D true r s
    negative := by
      intro W hW hWdiag
      have h1 := cutoffRaw_tendsto_end D false r s W hW hWdiag
      rw [Filter.eventually_atTop] at h1; rw [Filter.eventually_atBot]
      obtain ⟨M, hM⟩ := h1
      exact ⟨-M, fun x hx t => by simpa [floerOrbitAt] using hM (-x) (by linarith) t⟩ }

private lemma cutoffMap_inTube {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) : (cutoffMap D r s).inTube b (D.A b) (D.L - 1) := by
  intro y hy
  change cutoffRaw D r s ((y 0 : FloerTime), if b then y 1 else -(y 1)) ∈ (D.A b).image (y 0 : FloerTime)
  cases b with
  | true =>
    simp only [↓reduceIte, cutoffRaw_pos D r s (y 0 : FloerTime) (y 1) hy]
    exact ((D.A true).log_exp _ _ (cutoffRaw_dom D true r s _ _ hy)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cutoffRaw_neg D r s (y 0 : FloerTime) (-(y 1)) (by linarith), neg_neg]
    exact ((D.A false).log_exp _ _ (cutoffRaw_dom D false r s (y 0 : FloerTime) (y 1) hy)).1

private lemma cutoffMap_logAt {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) (y : PlaneCoord) (hy : D.L - 1 ≤ y 1) :
    (cutoffMap D r s).logAt b (D.A b) y = (1 - (r : ℝ) * cutoffChi D.L (y 1)) • (γ s).map.logAt b (D.A b) y := by
  change (D.A b).log (y 0 : FloerTime) (cutoffRaw D r s ((y 0 : FloerTime), if b then y 1 else -(y 1))) = _
  cases b with
  | true =>
    simp only [↓reduceIte, cutoffRaw_pos D r s (y 0 : FloerTime) (y 1) hy]
    exact ((D.A true).log_exp _ _ (cutoffRaw_dom D true r s _ _ hy)).2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cutoffRaw_neg D r s (y 0 : FloerTime) (-(y 1)) (by linarith), neg_neg]
    exact ((D.A false).log_exp _ _ (cutoffRaw_dom D false r s (y 0 : FloerTime) (y 1) hy)).2

private lemma cutoffMap_logAt_far {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) (y : PlaneCoord) (hy : D.L + 1 ≤ y 1) :
    (cutoffMap D r s).logAt b (D.A b) y = (1 - (r : ℝ)) • (γ s).map.logAt b (D.A b) y := by
  rw [cutoffMap_logAt D b r s y (by linarith), cutoffChi_one hy, mul_one]

private lemma cutoffMap_tail {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (b : Bool) (r s : unitInterval) :
    FloerTailBound k δ (D.L - 1) ((cutoffMap D r s).logAt b (D.A b)) ⊤ := by
  let φ : ℝ → ℝ := fun x => 1 - (r : ℝ) * cutoffChi D.L x
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_const.mul (cutoffChi_contDiff D.L))
  have hmul := floerTailBound_mul_smooth_s (D.hL_unif b s).2.1 hφ
    (fun m => by
      have hK : IsCompact (Icc (D.L - 1) (D.L + 2)) := isCompact_Icc
      have hc : ContinuousOn (fun x => ‖iteratedDeriv m φ x‖) (Icc (D.L - 1) (D.L + 2)) :=
        (hφ.continuous_iteratedDeriv m (by exact_mod_cast le_top)).norm.continuousOn
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
      refine ⟨max (max C (max (1 : ℝ) |1 - (r : ℝ)|)) 0, fun x => ?_⟩
      have hzero_id : ∀ (n : ℕ) (z : ℝ), iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) z = 0 := by
        intro n; induction n with
        | zero => intro z; simp [iteratedDeriv_zero]
        | succ n ih => intro z; rw [iteratedDeriv_succ', deriv_const']; exact ih z
      by_cases hlo : x < D.L
      · have hev : φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlo] with t ht
          dsimp only [φ]; rw [cutoffChi_zero ht.le, mul_zero, sub_zero]
        rw [hev.iteratedDeriv_eq]
        cases m with
        | zero => simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_one]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
        | succ m' => rw [iteratedDeriv_succ', deriv_const', hzero_id]; simp
      · by_cases hhi : D.L + 1 < x
        · have hev : φ =ᶠ[𝓝 x] fun _ => 1 - (r : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hhi] with t ht
            dsimp only [φ]; rw [cutoffChi_one ht.le, mul_one]
          rw [hev.iteratedDeriv_eq]
          cases m with
          | zero => simp only [iteratedDeriv_zero, Real.norm_eq_abs]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
          | succ m' => rw [iteratedDeriv_succ', deriv_const', hzero_id]; simp
        · simpa only [norm_norm] using (hC x ⟨by linarith, by linarith⟩).trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨G, hG, hlt⟩ := hmul
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
  refine (chartWeakDerivWord_congr (endStrip (D.L - 1)) (chartDirectionWord ab) ?_ (G i ab)).1 (hG i ab hab).1
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
  exact (congrFun (cutoffMap_logAt D b r s y hy.le) i).symm

private lemma cutoffMap_localW_end {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) (x : T.M) (n : ℕ) (e' : T.E ≃L[ℝ] Fin n → ℝ)
    (b : Bool) (z₀ : PlaneCoord) (hz₀1 : D.L - 1 < z₀ 1)
    (hz₀_src : (cutoffMap D r s).outward b z₀ ∈ (extChartAt T.I x).source) :
    ∃ B₀ : Set PlaneCoord, IsOpen B₀ ∧ z₀ ∈ B₀ ∧
      ∀ j : Fin n, IsChartSobolev B₀ k 2 (fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward b y)) j) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let W : Set (ℝ × (Fin (D.A b).n → ℝ)) :=
    {z | z.2 ∈ (D.A b).dom (z.1 : FloerTime) ∧ (D.A b).exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
  have hW : IsOpen W :=
    (D.A b).smoothExp.continuousOn.isOpen_inter_preimage (D.A b).openDom (isOpen_extChartAt_source x)
  let Φ : ℝ × (Fin (D.A b).n → ℝ) → Fin n → ℝ := fun z =>
    e' (extChartAt T.I x ((D.A b).exp (z.1 : FloerTime) z.2))
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.A b).n → ℝ)) T.I ∞
        (fun z : ℝ × (Fin (D.A b).n → ℝ) => (D.A b).exp (z.1 : FloerTime) z.2) W :=
      (D.A b).smoothExp.mono fun _ hz => hz.1
    have h2 := contMDiffOn_extChartAt.comp h1 (fun _ hz => by simpa [extChartAt_source] using hz.2)
    exact e'.contDiff.comp_contDiffOn (contDiffOn_of_prod_model h2)
  have hOstrip : IsOpen (endStrip (D.L - 1)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hf_cont : ContinuousOn (fun y : PlaneCoord => (y 0, (cutoffMap D r s).logAt b (D.A b) y)) (endStrip (D.L - 1)) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
      ((D.A b).smoothLog.continuousOn.comp
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (FloerEndMap.Tube.outward_cont (cutoffMap D r s) b)).continuousOn
        fun y hy => cutoffMap_inTube D b r s y hy.le)
  have hz₀W : (z₀ 0, (cutoffMap D r s).logAt b (D.A b) z₀) ∈ W := by
    have h1 := (D.A b).exp_log (z₀ 0 : FloerTime) _ (cutoffMap_inTube D b r s z₀ hz₀1.le)
    refine ⟨h1.1, ?_⟩
    dsimp only [FloerCylinderMap.logAt]
    rw [h1.2]; exact hz₀_src
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (hf_cont.isOpen_inter_preimage hOstrip hW) z₀ ⟨hz₀1, hz₀W⟩
  set U₀ := ball z₀ (ρ₀ / 2); set B₀ := ball z₀ (ρ₀ / 4)
  have hclU₀ : closure U₀ ⊆ endStrip (D.L - 1) ∩ (fun y => (y 0, (cutoffMap D r s).logAt b (D.A b) y)) ⁻¹' W := fun y hy => by
    rw [closure_ball z₀ (by positivity)] at hy
    exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
  have hK_comp : IsCompact ((fun y => (y 0, (cutoffMap D r s).logAt b (D.A b) y)) '' closure U₀) :=
    (isCompact_closure_ball' z₀ (ρ₀ / 2)).image_of_continuousOn (hf_cont.mono fun y hy => (hclU₀ hy).1)
  have hf_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => (cutoffMap D r s).logAt b (D.A b) y i) := fun i =>
    isChartSobolev_of_tail D.hδ0 (by linarith [D.hL_ge2]) (cutoffMap_tail D b r s) isOpen_ball
      (isCompact_closure_ball' z₀ (ρ₀ / 2)) (fun y hy => (hclU₀ hy).1) i
  have hRne : (∑ i, chartSobolevENorm U₀ k 2 (fun y => (cutoffMap D r s).logAt b (D.A b) y i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hf_sob i)
  have hBU : IsChartRelCompact B₀ U₀ :=
    ⟨isCompact_closure_ball' z₀ (ρ₀ / 4), fun y hy => by
      rw [closure_ball z₀ (by positivity)] at hy
      exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
  obtain ⟨_, _, hcomp⟩ := FloerEndMap.Tube.Comp.compositionGeneralBound
    (D.A b).n n k D.hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp
    (by rintro _ ⟨y, hy, rfl⟩; exact (hclU₀ hy).2) Φ hΦ _ hRne
  have hres := (hcomp ((cutoffMap D r s).logAt b (D.A b))
    (continuous_snd.comp_continuousOn (hf_cont.mono fun y hy => (hclU₀ (subset_closure hy)).1))
    (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
  refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), fun j => ?_⟩
  obtain ⟨G, hG⟩ := hres j
  refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  have hyU : y ∈ endStrip (D.L - 1) := (hclU₀ (subset_closure (hBU.2 (subset_closure hy)))).1
  show e' (extChartAt T.I x ((cutoffMap D r s).outward b y)) j = Φ (y 0, (cutoffMap D r s).logAt b (D.A b) y) j
  simp only [Φ]
  rw [(cutoffMap D r s).exp_logAt b (D.A b) (cutoffMap_inTube D b r s) y hyU.le]

private lemma cutoffMap_localW {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) : (cutoffMap D r s).localW k := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro x V hV hVc hpatch n e'
  have hloc : ∀ y₀ ∈ closure V, ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
      ∀ j : Fin n, IsChartSobolev B k 2 (fun y => (cutoffMap D r s).coord x e' y j) := by
    intro y₀ hy₀
    by_cases hyL : |y₀ 1| < D.L
    · have hopen1 : IsOpen {y : PlaneCoord | |y 1| < D.L} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
      have hopen2 : IsOpen ((γ s).map.outward true ⁻¹' (extChartAt T.I x).source) :=
        (isOpen_extChartAt_source x).preimage (FloerEndMap.Tube.outward_cont (γ s).map true)
      have hy₀_mem : y₀ ∈ {y : PlaneCoord | |y 1| < D.L} ∩ ((γ s).map.outward true ⁻¹' (extChartAt T.I x).source) := by
        refine ⟨hyL, ?_⟩
        have heq : (γ s).map.outward true y₀ = (cutoffMap D r s).outward true y₀ := by
          change (γ s).map.u ((y₀ 0 : FloerTime), y₀ 1) = cutoffRaw D r s ((y₀ 0 : FloerTime), y₀ 1)
          dsimp only [cutoffRaw]; rw [if_neg (by linarith [(abs_lt.1 hyL).2]), if_neg (by linarith [(abs_lt.1 hyL).1])]
        show (γ s).map.outward true y₀ ∈ (extChartAt T.I x).source
        rw [heq]; exact hpatch hy₀
      obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) y₀ hy₀_mem
      refine ⟨ball y₀ (ρ₀ / 2), isOpen_ball, mem_ball_self (half_pos hρ₀), fun j => ?_⟩
      have hBpatch : (γ s).map.inPatch x (ball y₀ (ρ₀ / 2)) := fun y hy => by
        rw [closure_ball y₀ (half_pos hρ₀).ne'] at hy
        exact (hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (half_lt_self hρ₀)))).2
      have hsob := (γ s).weighted.1 x (ball y₀ (ρ₀ / 2)) isOpen_ball (isCompact_closure_ball' y₀ (ρ₀ / 2)) hBpatch n e' j
      obtain ⟨G, hG⟩ := hsob
      refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyl : |y 1| < D.L := (hball (ball_subset_ball (half_le_self hρ₀.le) hy)).1
      show (cutoffMap D r s).coord x e' y j = (γ s).map.coord x e' y j
      simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
      change e' (extChartAt T.I x (cutoffRaw D r s ((y 0 : FloerTime), y 1))) j = _
      dsimp only [cutoffRaw]; rw [if_neg (by linarith [(abs_lt.1 hyl).2]), if_neg (by linarith [(abs_lt.1 hyl).1])]
    · have hyl : D.L ≤ |y₀ 1| := not_lt.1 hyL
      by_cases hpos : 0 ≤ y₀ 1
      · exact cutoffMap_localW_end D r s x n e' true y₀ (by linarith [abs_of_nonneg hpos]) (hpatch hy₀)
      · set z₀ := FloerBridge.reflIso false y₀
        have hz₀1 : D.L - 1 < z₀ 1 := by
          simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]; linarith [abs_of_neg (not_le.1 hpos)]
        have hz₀_src : (cutoffMap D r s).outward false z₀ ∈ (extChartAt T.I x).source := by
          have heq : (cutoffMap D r s).outward false z₀ = (cutoffMap D r s).outward true y₀ := by
            simp [z₀, FloerCylinderMap.outward, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          rw [heq]; exact hpatch hy₀
        obtain ⟨B₀, hB₀_open, hz₀B₀, hB₀_sob⟩ := cutoffMap_localW_end D r s x n e' false z₀ hz₀1 hz₀_src
        set B₁ := FloerBridge.reflIso false ⁻¹' B₀
        have hB₁_open : IsOpen B₁ := hB₀_open.preimage (FloerBridge.reflIso false).continuous
        have hB₁_pre : FloerBridge.reflIso false ⁻¹' B₁ = B₀ := by ext y; simp [B₁, refl_involutive']
        refine ⟨B₁, hB₁_open, hz₀B₀, fun j => ?_⟩
        have hsob_r := isChartSobolev_reflect' hB₁_open (by rw [hB₁_pre]; exact hB₀_sob j)
        obtain ⟨G, hG⟩ := hsob_r
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem hB₁_open.measurableSet] with y _
        simp [FloerCylinderMap.coord, FloerCylinderMap.outward, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
  choose B hBopen hyB hBsob using hloc
  obtain ⟨F, hFcov⟩ := hVc.elim_finite_subcover (fun q : closure V => B q.1 q.2)
    (fun q => hBopen q.1 q.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
  have hVcov : V ⊆ ⋃ q : F, B q.1.1 q.1.2 := fun y hy => by
    obtain ⟨q, hqF, hyq⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨q, hqF⟩, hyq⟩
  intro j
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.finiteCover (↥F) V hV
    (fun q : F => B q.1.1 q.1.2) (fun q => hBopen q.1.1 q.1.2) hVcov
    k 2 FloerLinearization.Continuity.Norms.TgtPatch.two_exp
    (fun _ => fun y => (cutoffMap D r s).coord x e' y j) (fun q => hBsob q.1.1 q.1.2 j)
    (fun y => (cutoffMap D r s).coord x e' y j) (fun _ => EventuallyEq.rfl)).1

private lemma cutoffMap_weighted {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r s : unitInterval) : (cutoffMap D r s).weighted k δ :=
  ⟨cutoffMap_localW D r s, fun b =>
    ⟨D.A b, D.L - 1, by linarith [D.hL_ge2], cutoffMap_inTube D b r s, cutoffMap_tail D b r s⟩⟩

private lemma cutoffMap_tail_open {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (a : FloerCylinderMap T p q) (b : Bool) (N : ℝ) (hN : D.L + 1 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    IsOpen {rs : unitInterval × unitInterval |
      (cutoffMap D rs.1 rs.2).inTube b (D.A b) N ∧
        FloerTailBound k δ N
          (fun y => (cutoffMap D rs.1 rs.2).logAt b (D.A b) y - a.logAt b (D.A b) y)
          (ENNReal.ofReal (ε ^ 2))} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨r₀, s₀⟩ ⟨_, htail₀⟩
  obtain ⟨ε₁, hε₁, hadd₁⟩ := floerTailBound_add_small hε htail₀
  have h0_zero : FloerTailBound k δ N (fun _ : PlaneCoord => (0 : Fin (D.A b).n → ℝ)) (ENNReal.ofReal ((ε₁ / 2) ^ 2)) :=
    FloerEndMap.Topo.tail_zero k δ N (D.A b).n (ENNReal.ofReal_pos.2 (sq_pos_of_pos (half_pos hε₁)))
  have hsum_half : ∀ {g₁ g₂ : PlaneCoord → Fin (D.A b).n → ℝ},
      FloerTailBound k δ N g₁ (ENNReal.ofReal ((ε₁ / 2) ^ 2)) →
      FloerTailBound k δ N g₂ (ENNReal.ofReal ((ε₁ / 2) ^ 2)) →
      FloerTailBound k δ N (fun y => g₁ y + g₂ y) (ENNReal.ofReal (ε₁ ^ 2)) := by
    intro g₁ g₂ ⟨G₁, hG₁, hlt₁⟩ ⟨G₂, hG₂, hlt₂⟩
    have hO : IsOpen (endStrip N) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    refine ⟨fun i ab y => G₁ i ab y + G₂ i ab y, fun i ab hab =>
      ⟨FloerEndMap.Topo.word_add hO _ _ _ _ _ (hG₁ i ab hab).1 (hG₂ i ab hab).1,
       fun y => by simp [(hG₁ i ab hab).2.1 y, (hG₂ i ab hab).2.1 y],
       (hG₁ i ab hab).2.2.add (hG₂ i ab hab).2.2⟩, ?_⟩
    have hle : ∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₁ i ab y + G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        2 * (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
        2 * (∑ i, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ab hab => ?_
      have hae_sub : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
        refine Measure.restrict_mono_ae ?_
        have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
          have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
              (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -N]) ⁻¹'
                (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
            ext y; simp [add_neg_eq_zero]
          rw [htr, measure_preimage_add_right]
          refine Measure.addHaar_submodule volume _ fun htop => ?_
          have hmem1 : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
            rw [htop]; trivial
          simp [planeDir] at hmem1
        filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyP
        exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)
      have hexpm : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
        Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      have h1m : AEMeasurable (fun y : PlaneCoord =>
          2 * ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (volume.restrict (endPeriod N)) :=
        ((((hG₁ i ab hab).2.2.mono_measure hae_sub).aemeasurable.pow_const 2).mul hexpm.aemeasurable).ennreal_ofReal.const_mul 2
      rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        ← lintegral_add_left' h1m]
      refine lintegral_mono fun y => ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
      have hsq : (G₁ i ab y + G₂ i ab y) ^ 2 ≤ 2 * (G₁ i ab y) ^ 2 + 2 * (G₂ i ab y) ^ 2 := by
        nlinarith [sq_nonneg (G₁ i ab y - G₂ i ab y)]
      nlinarith
    refine lt_of_le_of_lt hle ?_
    have hlt1' : 2 * (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
        2 * ENNReal.ofReal ((ε₁ / 2) ^ 2) :=
      ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) |>.2 hlt₁
    have hlt2' : 2 * (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
        2 * ENNReal.ofReal ((ε₁ / 2) ^ 2) :=
      ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) |>.2 hlt₂
    have hsum_lt := ENNReal.add_lt_add hlt1' hlt2'
    refine hsum_lt.trans_eq ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  obtain ⟨η_r, hη_r, hsmul_r⟩ := floerTailBound_smul
    (floerTailBound_mono_N (N' := N) (by linarith) (D.hL_unif b s₀).2.1) (half_pos hε₁)
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
  have hbas_s : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
      {z | z.2.inTube b (D.A b) N ∧
        FloerTailBound k δ N (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal ((ε₁ / 2) ^ 2))} :=
    FloerBasic.tail (γ s₀).map (γ s₀).weighted b (D.A b) (Set.mem_univ _) N (by linarith [D.hL_ge2])
      ⟨fun y hy => (D.hL_unif b s₀).1 y (by linarith),
        floerTailBound_mono_N (by linarith) (D.hL_unif b s₀).2.1⟩ (ε₁ / 2) (half_pos hε₁)
  have hW_s_open : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
      {z | z.2.inTube b (D.A b) N ∧
        FloerTailBound k δ N (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal ((ε₁ / 2) ^ 2))})) :=
    (TopologicalSpace.isOpen_generateFrom_of_mem hbas_s).preimage (continuous_induced_rng.1 D.hγ)
  have hs₀_mem : s₀ ∈ γ ⁻¹' (FloerStage.view ⁻¹'
      {z | z.2.inTube b (D.A b) N ∧
        FloerTailBound k δ N (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal ((ε₁ / 2) ^ 2))}) := by
    refine ⟨fun y hy => (D.hL_unif b s₀).1 y (by linarith), ?_⟩
    have h0 : (fun y => (γ s₀).map.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y) =
        fun _ (_ : Fin (D.A b).n) => (0 : ℝ) := by funext y i; simp
    rw [FloerStage.view, h0]; exact h0_zero
  have hr_mem : ∀ᶠ r : unitInterval in 𝓝 r₀, |(r₀ : ℝ) - (r : ℝ)| < η_r := by
    have hc : Continuous (fun r : unitInterval => |(r₀ : ℝ) - (r : ℝ)|) :=
      (continuous_const.sub continuous_subtype_val).abs
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hη_r))
  have hprod_rs : ∀ᶠ p : unitInterval × unitInterval in 𝓝 (r₀, s₀),
      |(r₀ : ℝ) - (p.1 : ℝ)| < η_r ∧
        p.2 ∈ γ ⁻¹' (FloerStage.view ⁻¹'
          {z | z.2.inTube b (D.A b) N ∧
            FloerTailBound k δ N (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
              (ENNReal.ofReal ((ε₁ / 2) ^ 2))}) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hr_mem (hW_s_open.mem_nhds hs₀_mem)
  filter_upwards [hprod_rs] with ⟨r, s⟩ ⟨hr_sm, _, hs_diff⟩
  refine ⟨fun y hy => cutoffMap_inTube D b r s y (by linarith), ?_⟩
  have hterm1 : FloerTailBound k δ N (fun y => ((r₀ : ℝ) - (r : ℝ)) • (γ s₀).map.logAt b (D.A b) y)
      (ENNReal.ofReal ((ε₁ / 2) ^ 2)) := hsmul_r ((r₀ : ℝ) - (r : ℝ)) hr_sm
  have hterm2 : FloerTailBound k δ N
      (fun y => (1 - (r : ℝ)) • ((γ s).map.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y))
      (ENNReal.ofReal ((ε₁ / 2) ^ 2)) :=
    floerTailBound_smul_le_one (by rw [abs_le]; constructor <;> linarith [r.2.1, r.2.2]) hs_diff
  have hcomb := hadd₁ _ (hsum_half hterm1 hterm2)
  obtain ⟨G, hG, hlt⟩ := hcomb
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
  refine (chartWeakDerivWord_congr (endStrip N) (chartDirectionWord ab) ?_ (G i ab)).1 (hG i ab hab).1
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
  have hyL1 : D.L + 1 ≤ y 1 := by linarith [mem_setOf.1 hy]
  show ((cutoffMap D r₀ s₀).logAt b (D.A b) y - a.logAt b (D.A b) y +
      (((r₀ : ℝ) - (r : ℝ)) • (γ s₀).map.logAt b (D.A b) y +
        (1 - (r : ℝ)) • ((γ s).map.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y))) i =
    ((cutoffMap D r s).logAt b (D.A b) y - a.logAt b (D.A b) y) i
  rw [cutoffMap_logAt_far D b r₀ s₀ y hyL1, cutoffMap_logAt_far D b r s y hyL1]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cutoffMap_core_end_cont {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (r₀ s₀ : unitInterval) (x : T.M) (n : ℕ) (e' : T.E ≃L[ℝ] Fin n → ℝ)
    (b : Bool) (z₀ : PlaneCoord) (hz₀1 : D.L - 1 < z₀ 1)
    (hz₀_src : (cutoffMap D r₀ s₀).outward b z₀ ∈ (extChartAt T.I x).source) :
    ∃ B_z : Set PlaneCoord, IsOpen B_z ∧ z₀ ∈ B_z ∧
      (∀ y ∈ B_z, D.L - 1 < y 1) ∧
      ∀ α : ℝ, 0 < α → ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀), ∀ j : Fin n,
        chartSobolevENorm B_z k 2
          (fun y => e' (extChartAt T.I x ((cutoffMap D rs.1 rs.2).outward b y)) j -
            e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward b y)) j) < ENNReal.ofReal α := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set m : ℕ := (D.A b).n
  let headVec : (Fin (m + 2) → ℝ) → (Fin m → ℝ) := fun w i => w ⟨i.1, by omega⟩
  let c1Val : (Fin (m + 2) → ℝ) → ℝ := fun w => w ⟨m, by omega⟩
  let c2Val : (Fin (m + 2) → ℝ) → ℝ := fun w => w ⟨m + 1, by omega⟩
  let scaledVec : (Fin (m + 2) → ℝ) → (Fin m → ℝ) := fun w => (1 - c1Val w * c2Val w) • headVec w
  have hscaled_sm : ContDiff ℝ ∞ scaledVec := by
    have hh : ContDiff ℝ ∞ headVec := contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (⟨i.1, by omega⟩ : Fin (m + 2))
    have h1 : ContDiff ℝ ∞ c1Val := contDiff_apply ℝ ℝ (⟨m, by omega⟩ : Fin (m + 2))
    have h2 : ContDiff ℝ ∞ c2Val := contDiff_apply ℝ ℝ (⟨m + 1, by omega⟩ : Fin (m + 2))
    exact (contDiff_const.sub (h1.mul h2)).smul hh
  let W_Φ : Set (ℝ × (Fin (m + 2) → ℝ)) :=
    {p | scaledVec p.2 ∈ (D.A b).dom (p.1 : FloerTime) ∧
      (D.A b).exp (p.1 : FloerTime) (scaledVec p.2) ∈ (extChartAt T.I x).source}
  have hW_Φ : IsOpen W_Φ := by
    have h1 : IsOpen {p : ℝ × (Fin (m + 2) → ℝ) | scaledVec p.2 ∈ (D.A b).dom (p.1 : FloerTime)} :=
      (D.A b).openDom.preimage (continuous_fst.prod_mk (hscaled_sm.continuous.comp continuous_snd))
    have h2 : ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) => (D.A b).exp (p.1 : FloerTime) (scaledVec p.2))
        {p | scaledVec p.2 ∈ (D.A b).dom (p.1 : FloerTime)} :=
      (D.A b).smoothExp.continuousOn.comp
        (continuous_fst.prod_mk (hscaled_sm.continuous.comp continuous_snd)).continuousOn
        fun _ hp => hp
    exact h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source x)
  let Φ : ℝ × (Fin (m + 2) → ℝ) → Fin n → ℝ := fun p =>
    e' (extChartAt T.I x ((D.A b).exp (p.1 : FloerTime) (scaledVec p.2)))
  have hΦ : ContDiffOn ℝ ∞ Φ W_Φ := by
    have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 2) → ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin m → ℝ)) ∞
        (fun p : ℝ × (Fin (m + 2) → ℝ) => (p.1, scaledVec p.2)) W_Φ :=
      (contMDiff_fst.prod_mk (hscaled_sm.contMDiff.comp contMDiff_snd)).contMDiffOn
    have hexp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 2) → ℝ)) T.I ∞
        (fun p : ℝ × (Fin (m + 2) → ℝ) => (D.A b).exp (p.1 : FloerTime) (scaledVec p.2)) W_Φ :=
      (D.A b).smoothExp.comp hpair fun _ hp => hp.1
    have hch := contMDiffOn_extChartAt.comp hexp
      fun _ hp => by simpa [extChartAt_source] using hp.2
    exact e'.contDiff.comp_contDiffOn (contDiffOn_of_prod_model hch)
  let vec : unitInterval × unitInterval → PlaneCoord → Fin (m + 2) → ℝ := fun rs z i =>
    if hi : i.1 < m then (γ rs.2).map.logAt b (D.A b) z ⟨i.1, hi⟩
    else if i.1 = m then (rs.1 : ℝ)
    else cutoffChi D.L (z 1)
  have hvec_scaled : ∀ rs z, D.L - 1 ≤ z 1 →
      scaledVec (vec rs z) = (cutoffMap D rs.1 rs.2).logAt b (D.A b) z := fun rs z hz => by
    rw [cutoffMap_logAt D b rs.1 rs.2 z hz]
    ext i
    have hc1 : c1Val (vec rs z) = (rs.1 : ℝ) := by simp [c1Val, vec]
    have hc2 : c2Val (vec rs z) = cutoffChi D.L (z 1) := by simp [c2Val, vec]
    have hh : headVec (vec rs z) i = (γ rs.2).map.logAt b (D.A b) z i := by
      simp [headVec, vec, i.2]
    simp [scaledVec, hc1, hc2, hh]
  have hOstrip : IsOpen (endStrip (D.L - 1)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hlog_joint : ContinuousOn (fun p : (unitInterval × unitInterval) × PlaneCoord =>
      (γ p.1.2).map.logAt b (D.A b) p.2) (univ ×ˢ endStrip (D.L - 1)) :=
    (D.A b).smoothLog.continuousOn.comp
      (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
        ((continuous_loop_outward γ D.hγ b).comp
          ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))).continuousOn
      fun p hp => (D.hL_unif b p.1.2).1 p.2 hp.2.le
  have hvec_joint : ContinuousOn (fun p : (unitInterval × unitInterval) × PlaneCoord =>
      (p.2 0, vec p.1 p.2)) (univ ×ˢ endStrip (D.L - 1)) := by
    refine ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.prod
      (continuousOn_pi.2 fun i => ?_)
    dsimp only [vec]
    split_ifs with hi hm
    · exact (continuous_apply ⟨i.1, hi⟩).comp_continuousOn hlog_joint
    · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousOn
    · exact ((cutoffChi_contDiff D.L).continuous.comp
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).continuousOn
  have hz₀_mem : ((r₀, s₀), z₀) ∈ (univ ×ˢ endStrip (D.L - 1)) ∩
      (fun p : (unitInterval × unitInterval) × PlaneCoord => (p.2 0, vec p.1 p.2)) ⁻¹' W_Φ := by
    refine ⟨⟨mem_univ _, hz₀1⟩, ?_⟩
    have hs1 := hvec_scaled (r₀, s₀) z₀ hz₀1.le
    have h1 := (D.A b).exp_log (z₀ 0 : FloerTime) _ (cutoffMap_inTube D b r₀ s₀ z₀ hz₀1.le)
    refine ⟨by dsimp only; rw [hs1]; exact h1.1, ?_⟩
    dsimp only; rw [hs1]; dsimp only [FloerCylinderMap.logAt]; rw [h1.2]; exact hz₀_src
  have hpre_open : IsOpen ((univ ×ˢ endStrip (D.L - 1)) ∩
      (fun p : (unitInterval × unitInterval) × PlaneCoord => (p.2 0, vec p.1 p.2)) ⁻¹' W_Φ) :=
    hvec_joint.isOpen_inter_preimage (isOpen_univ.prod hOstrip) hW_Φ
  obtain ⟨ρ_rs, hρ_rs, hball_rs⟩ := Metric.isOpen_iff.1 hpre_open ((r₀, s₀), z₀) hz₀_mem
  set U₀ := ball z₀ (ρ_rs / 2); set B_z := ball z₀ (ρ_rs / 4)
  have hBU : IsChartRelCompact B_z U₀ :=
    ⟨isCompact_closure_ball' z₀ (ρ_rs / 4), fun z hz => by
      rw [closure_ball z₀ (by positivity)] at hz
      exact mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by linarith))⟩
  have hclU₀_strip : closure U₀ ⊆ endStrip (D.L - 1) := fun z hz => by
    rw [closure_ball z₀ (by positivity)] at hz
    have hmem : ((r₀, s₀), z) ∈ ball ((r₀, s₀), z₀) ρ_rs := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hρ_rs ((mem_closedBall.1 hz).trans_lt (half_lt_self hρ_rs))
    exact (hball_rs hmem).1.2
  set K_rs : Set (unitInterval × unitInterval) := closedBall (r₀, s₀) (ρ_rs / 2)
  have hK_rs_comp : IsCompact K_rs := isCompact_closedBall _ _
  have hK_prod_sub : K_rs ×ˢ closure U₀ ⊆ (univ ×ˢ endStrip (D.L - 1)) ∩
      (fun p : (unitInterval × unitInterval) × PlaneCoord => (p.2 0, vec p.1 p.2)) ⁻¹' W_Φ := by
    rintro ⟨rs, z⟩ ⟨hrs, hz⟩
    rw [closure_ball z₀ (by positivity)] at hz
    have hmem : (rs, z) ∈ ball ((r₀, s₀), z₀) ρ_rs := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((mem_closedBall.1 hrs).trans_lt (half_lt_self hρ_rs))
        ((mem_closedBall.1 hz).trans_lt (half_lt_self hρ_rs))
    exact hball_rs hmem
  set K_Φ : Set (ℝ × (Fin (m + 2) → ℝ)) :=
    (fun p : (unitInterval × unitInterval) × PlaneCoord => (p.2 0, vec p.1 p.2)) '' (K_rs ×ˢ closure U₀)
  have hK_Φ_comp : IsCompact K_Φ :=
    (hK_rs_comp.prod (isCompact_closure_ball' z₀ (ρ_rs / 2))).image_of_continuousOn
      (hvec_joint.mono fun p hp => (hK_prod_sub hp).1)
  have hK_Φ_sub : K_Φ ⊆ W_Φ := by rintro _ ⟨p, hp, rfl⟩; exact (hK_prod_sub hp).2
  have hvec0_sob : ∀ i : Fin (m + 2), IsChartSobolev U₀ k 2 (fun z => vec (r₀, s₀) z i) := by
    intro i; dsimp only [vec]; split_ifs with hi hm
    · exact isChartSobolev_of_tail D.hδ0 (by linarith [D.hL_ge2]) (D.hL_unif b s₀).2.1 isOpen_ball
        (isCompact_closure_ball' z₀ (ρ_rs / 2)) hclU₀_strip ⟨i.1, hi⟩
    · exact Rows.Evaluations.isChartSobolev_of_smoothOn isOpen_ball isOpen_univ
        (isCompact_closure_ball' z₀ (ρ_rs / 2)) subset_closure (subset_univ _) (fun _ => contDiffOn_const) k
    · exact Rows.Evaluations.isChartSobolev_of_smoothOn isOpen_ball isOpen_univ
        (isCompact_closure_ball' z₀ (ρ_rs / 2)) subset_closure (subset_univ _)
        (fun _ => (((cutoffChi_contDiff D.L).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).contDiffOn).of_le (by exact_mod_cast le_top)) k
  obtain ⟨C_tail, hC_tail, htail_enorm⟩ := enorm_le_of_tailBound (n := m) (k := k)
    D.hδ0 (by linarith [D.hL_ge2]) isOpen_ball (isCompact_closure_ball' z₀ (ρ_rs / 2)) hclU₀_strip
  have h1_sob : IsChartSobolev U₀ k 2 (fun _ : PlaneCoord => (1 : ℝ)) :=
    Rows.Evaluations.isChartSobolev_of_smoothOn isOpen_ball isOpen_univ
      (isCompact_closure_ball' z₀ (ρ_rs / 2)) subset_closure (subset_univ _) (fun _ => contDiffOn_const) k
  have h1_ne : chartSobolevENorm U₀ k 2 (fun _ : PlaneCoord => (1 : ℝ)) ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball h1_sob
  set M1 : ℝ := (chartSobolevENorm U₀ k 2 (fun _ : PlaneCoord => (1 : ℝ))).toReal + 1
  have hM1_pos : 0 < M1 := by dsimp [M1]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm U₀ k 2 (fun _ => (1 : ℝ)))]
  refine ⟨B_z, isOpen_ball, mem_ball_self (by positivity),
    fun y hy => hclU₀_strip (subset_closure (hBU.2 (subset_closure hy))), fun α hα => ?_⟩
  obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto D.hk4 isOpen_ball (isCompact_closure_ball' z₀ (ρ_rs / 2))
    isOpen_ball hBU hW_Φ hK_Φ_comp hK_Φ_sub Φ hΦ (vec (r₀, s₀))
    (continuous_snd.comp_continuousOn (hvec_joint.comp (((continuous_const (y := (r₀, s₀))).prod_mk continuous_id).continuousOn (s := U₀))
      fun z hz => ⟨mem_univ _, hclU₀_strip (subset_closure hz)⟩))
    (fun z hz => ⟨((r₀, s₀), z), ⟨mem_closedBall_self (by positivity), subset_closure hz⟩, rfl⟩)
    hvec0_sob hα
  set ε_s : ℝ := η / (2 * ((m : ℝ) + 1) * C_tail)
  have hε_s : 0 < ε_s := by positivity
  set δ_r : ℝ := η / (2 * M1)
  have hδ_r : 0 < δ_r := by positivity
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  have hbas_s : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
      {z | z.2.inTube b (D.A b) (D.L - 1) ∧
        FloerTailBound k δ (D.L - 1) (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal (ε_s ^ 2))} :=
    FloerBasic.tail (γ s₀).map (γ s₀).weighted b (D.A b) (Set.mem_univ _) (D.L - 1) (by linarith [D.hL_ge2])
      ⟨(D.hL_unif b s₀).1, (D.hL_unif b s₀).2.1⟩ ε_s hε_s
  have hW_s_open : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
      {z | z.2.inTube b (D.A b) (D.L - 1) ∧
        FloerTailBound k δ (D.L - 1) (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal (ε_s ^ 2))})) :=
    (TopologicalSpace.isOpen_generateFrom_of_mem hbas_s).preimage (continuous_induced_rng.1 D.hγ)
  have hs₀_mem : s₀ ∈ γ ⁻¹' (FloerStage.view ⁻¹'
      {z | z.2.inTube b (D.A b) (D.L - 1) ∧
        FloerTailBound k δ (D.L - 1) (fun y => z.2.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
          (ENNReal.ofReal (ε_s ^ 2))}) := by
    refine ⟨(D.hL_unif b s₀).1, ?_⟩
    have h0 : (fun y => (γ s₀).map.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y) =
        fun _ (_ : Fin m) => (0 : ℝ) := by funext y i; simp
    rw [FloerStage.view, h0]
    exact FloerEndMap.Topo.tail_zero k δ (D.L - 1) m (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε_s))
  have hKrs_nhds : K_rs ∈ 𝓝 (r₀, s₀) := closedBall_mem_nhds (r₀, s₀) (half_pos hρ_rs)
  have hr_nhds : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀), |(rs.1 : ℝ) - (r₀ : ℝ)| < δ_r := by
    have hc : Continuous (fun rs : unitInterval × unitInterval => |(rs.1 : ℝ) - (r₀ : ℝ)|) :=
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ_r))
  have hs_nhds : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀),
      FloerTailBound k δ (D.L - 1) (fun y => (γ rs.2).map.logAt b (D.A b) y - (γ s₀).map.logAt b (D.A b) y)
        (ENNReal.ofReal (ε_s ^ 2)) :=
    (continuous_snd.continuousAt.eventually (hW_s_open.mem_nhds hs₀_mem)).mono fun rs hrs => hrs.2
  filter_upwards [hKrs_nhds, hr_nhds, hs_nhds] with ⟨r, s⟩ hrsK hr_sm hs_tail
  have hsum_le : (∑ i : Fin (m + 2),
      chartSobolevENorm U₀ k 2 (fun z => vec (r, s) z i - vec (r₀, s₀) z i)) ≤ ENNReal.ofReal η := by
    have hterm : ∀ i : Fin (m + 2),
        chartSobolevENorm U₀ k 2 (fun z => vec (r, s) z i - vec (r₀, s₀) z i) ≤
          if i.1 < m then ENNReal.ofReal (C_tail * ε_s)
          else if i.1 = m then ENNReal.ofReal (δ_r * M1)
          else 0 := by
      intro i; dsimp only [vec]
      split_ifs with hi hm
      · exact htail_enorm hε_s hs_tail ⟨i.1, hi⟩
      · have h1 := chartSobolevENorm_const_le isOpen_ball (isCompact_closure_ball' z₀ (ρ_rs / 2)) k ((r : ℝ) - (r₀ : ℝ))
        refine h1.trans ?_
        have h1le : chartSobolevENorm U₀ k 2 (fun _ : PlaneCoord => (1 : ℝ)) ≤ ENNReal.ofReal M1 := by
          rw [← ENNReal.ofReal_toReal h1_ne]; exact ENNReal.ofReal_le_ofReal (by dsimp [M1]; linarith)
        calc ENNReal.ofReal |(r : ℝ) - (r₀ : ℝ)| * chartSobolevENorm U₀ k 2 (fun _ => (1 : ℝ))
            ≤ ENNReal.ofReal δ_r * ENNReal.ofReal M1 := mul_le_mul' (ENNReal.ofReal_le_ofReal hr_sm.le) h1le
          _ = ENNReal.ofReal (δ_r * M1) := (ENNReal.ofReal_mul hδ_r.le).symm
      · have h0 : (fun z : PlaneCoord => cutoffChi D.L (z 1) - cutoffChi D.L (z 1)) = fun _ => 0 := by funext z; simp
        rw [h0]
        have hjet : HasChartWeakJet U₀ k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
          fun ab _ => ⟨FloerEndMap.Topo.word_zero U₀ _, Memℒp.zero⟩
        have hle := FloerEndMap.Tube.enorm_le_jet hjet
        have hpow0 : chartJetNormPow U₀ k 2 (fun _ _ => 0) = 0 := by unfold chartJetNormPow; simp
        rw [hpow0, ENNReal.zero_rpow_of_pos (by norm_num)] at hle
        exact hle
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    have hsplit : (∑ i : Fin (m + 2),
        if i.1 < m then ENNReal.ofReal (C_tail * ε_s)
        else if i.1 = m then ENNReal.ofReal (δ_r * M1)
        else (0 : ℝ≥0∞)) ≤
        ENNReal.ofReal ((m : ℝ) * (C_tail * ε_s)) + ENNReal.ofReal (δ_r * M1) := by
      have hcard_lt : (Finset.univ.filter fun i : Fin (m + 2) => i.1 < m).card ≤ m := by
        have hsub : (Finset.univ.filter fun i : Fin (m + 2) => i.1 < m) ⊆
            Finset.image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 2))) Finset.univ := by
          intro i hi; rw [Finset.mem_filter] at hi
          exact Finset.mem_image.2 ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      have hcard_eq : (Finset.univ.filter fun i : Fin (m + 2) => i.1 = m).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun i : Fin (m + 2) => i.1 = m) ⊆ {⟨m, by omega⟩} := by
          intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]; exact Fin.ext hi.2
        exact (Finset.card_le_card hsub).trans (by simp)
      have hle_sum : (∑ i : Fin (m + 2),
          if i.1 < m then ENNReal.ofReal (C_tail * ε_s)
          else if i.1 = m then ENNReal.ofReal (δ_r * M1) else 0) ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => i.1 < m), ENNReal.ofReal (C_tail * ε_s)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => i.1 = m), ENNReal.ofReal (δ_r * M1)) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs <;> simp
      refine hle_sum.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      refine add_le_add ?_ ?_
      · calc ((Finset.univ.filter fun i : Fin (m + 2) => i.1 < m).card : ℝ≥0∞) * ENNReal.ofReal (C_tail * ε_s)
            ≤ (m : ℝ≥0∞) * ENNReal.ofReal (C_tail * ε_s) := mul_le_mul_right' (Nat.cast_le.2 hcard_lt) _
          _ = ENNReal.ofReal ((m : ℝ) * (C_tail * ε_s)) := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      · calc ((Finset.univ.filter fun i : Fin (m + 2) => i.1 = m).card : ℝ≥0∞) * ENNReal.ofReal (δ_r * M1)
            ≤ 1 * ENNReal.ofReal (δ_r * M1) := mul_le_mul_right' (by exact_mod_cast hcard_eq) _
          _ = ENNReal.ofReal (δ_r * M1) := one_mul _
    refine hsplit.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (m : ℝ) * (C_tail * ε_s) ≤ η / 2 := by
      dsimp [ε_s]
      have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) * C_tail := by positivity
      have hle1 : (m : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have : (m : ℝ) * (C_tail * (η / (2 * ((m : ℝ) + 1) * C_tail))) ≤
          ((m : ℝ) + 1) * (C_tail * (η / (2 * ((m : ℝ) + 1) * C_tail))) := by gcongr
      refine this.trans_eq ?_
      field_simp [hC_tail.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
    have h2 : δ_r * M1 = η / 2 := by dsimp [δ_r]; field_simp [hM1_pos.ne']; ring
    exact (add_le_add h1 h2.le).trans_eq (add_halves η)
  obtain ⟨_, hlt_B⟩ := hcomp (vec (r, s))
    (continuous_snd.comp_continuousOn (hvec_joint.comp (((continuous_const (y := (r, s))).prod_mk continuous_id).continuousOn (s := U₀))
      fun z hz => ⟨mem_univ _, hclU₀_strip (subset_closure hz)⟩))
    (fun z hz => ⟨((r, s), z), ⟨hrsK, subset_closure hz⟩, rfl⟩)
    hsum_le
  intro j
  have hae : (fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward b y)) j -
      e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward b y)) j) =ᵐ[volume.restrict B_z]
      fun y => Φ (y 0, vec (r, s) y) j - Φ (y 0, vec (r₀, s₀) y) j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyU : y ∈ endStrip (D.L - 1) := hclU₀_strip (subset_closure (hBU.2 (subset_closure hy)))
    simp only [Φ, hvec_scaled (r, s) y hyU.le, hvec_scaled (r₀, s₀) y hyU.le]
    rw [(cutoffMap D r s).exp_logAt b (D.A b) (cutoffMap_inTube D b r s) y hyU.le,
      (cutoffMap D r₀ s₀).exp_logAt b (D.A b) (cutoffMap_inTube D b r₀ s₀) y hyU.le]
  rw [chartSobolevENorm_congr_ae' hae]
  exact lt_of_le_of_lt (Finset.single_le_sum
    (f := fun j' => chartSobolevENorm B_z k 2 (fun y => Φ (y 0, vec (r, s) y) j' - Φ (y 0, vec (r₀, s₀) y) j'))
    (fun _ _ => zero_le _) (Finset.mem_univ j)) hlt_B

private lemma cutoffMap_core_open {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R} (D : CutoffData γ)
    (a : FloerCylinderMap T p q) (ha : a.weighted k δ)
    (x : T.M) (V : Set PlaneCoord) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (ha_patch : a.inPatch x V) (n : ℕ) (e' : T.E ≃L[ℝ] Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {rs : unitInterval × unitInterval |
      (cutoffMap D rs.1 rs.2).inPatch x V ∧
        ∀ j : Fin n,
          chartSobolevENorm V k 2 (fun y => (cutoffMap D rs.1 rs.2).coord x e' y j - a.coord x e' y j) <
            ENNReal.ofReal ε} := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨r₀, s₀⟩ ⟨hpatch₀, hnorm₀⟩
  dsimp only at hpatch₀ hnorm₀
  have hpatch_nhds : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀), (cutoffMap D rs.1 rs.2).inPatch x V := by
    have hout_c : Continuous (fun z : (unitInterval × unitInterval) × PlaneCoord =>
        (cutoffMap D z.1.1 z.1.2).outward true z.2) :=
      (cutoffRaw_cont D).comp (continuous_fst.prod_mk
        ((QuotientAddGroup.continuous_mk.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)))
    exact hVc.eventually_forall_of_forall_eventually fun y hy =>
      hout_c.continuousAt.eventually ((isOpen_extChartAt_source x).mem_nhds (hpatch₀ hy))
  have hmargin_ex : ∃ ε' : ℝ, 0 < ε' ∧ ∀ j : Fin n,
      chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) +
        ENNReal.ofReal ε' < ENNReal.ofReal ε := by
    have hlt_real : ∀ j : Fin n,
        (chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j)).toReal < ε := fun j => by
      have hne : chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) ≠ ⊤ :=
        ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rw [ENNReal.ofReal_toReal hne]; exact hnorm₀ j)
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · let gaps : Fin n → ℝ := fun j =>
        (ε - (chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j)).toReal) / 2
      obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ gaps hne
      refine ⟨gaps j₀, div_pos (sub_pos.2 (hlt_real j₀)) two_pos, fun j => ?_⟩
      have hne_j := ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hne_j, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (div_pos (sub_pos.2 (hlt_real j₀)) two_pos).le]
      have hgj := hmin j (Finset.mem_univ j)
      dsimp only [gaps] at hgj ⊢
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith [hgj, hlt_real j])
    · refine ⟨ε / 2, half_pos hε, fun j => (hne ⟨j, Finset.mem_univ j⟩).elim⟩
  obtain ⟨ε', hε', hmargin_lt⟩ := hmargin_ex
  have hloc_cont : ∀ y₀ ∈ closure V, ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
      ∀ α : ℝ, 0 < α → ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀), ∀ j : Fin n,
        chartSobolevENorm B k 2 (fun y => (cutoffMap D rs.1 rs.2).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) <
          ENNReal.ofReal α := by
    intro y₀ hy₀
    by_cases hyL : |y₀ 1| < D.L
    · have hopen1 : IsOpen {y : PlaneCoord | |y 1| < D.L} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
      have hopen2 : IsOpen ((γ s₀).map.outward true ⁻¹' (extChartAt T.I x).source) :=
        (isOpen_extChartAt_source x).preimage (FloerEndMap.Tube.outward_cont (γ s₀).map true)
      have hy₀_mem : y₀ ∈ {y : PlaneCoord | |y 1| < D.L} ∩ ((γ s₀).map.outward true ⁻¹' (extChartAt T.I x).source) := by
        refine ⟨hyL, ?_⟩
        have heq : (γ s₀).map.outward true y₀ = (cutoffMap D r₀ s₀).outward true y₀ := by
          change (γ s₀).map.u ((y₀ 0 : FloerTime), y₀ 1) = cutoffRaw D r₀ s₀ ((y₀ 0 : FloerTime), y₀ 1)
          dsimp only [cutoffRaw]; rw [if_neg (by linarith [(abs_lt.1 hyL).2]), if_neg (by linarith [(abs_lt.1 hyL).1])]
        show (γ s₀).map.outward true y₀ ∈ (extChartAt T.I x).source
        rw [heq]; exact hpatch₀ hy₀
      obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 (hopen1.inter hopen2) y₀ hy₀_mem
      set B₀ := ball y₀ (ρ₀ / 2)
      refine ⟨B₀, isOpen_ball, mem_ball_self (half_pos hρ₀), fun α hα => ?_⟩
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
      letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
      have hBpatch : (γ s₀).map.inPatch x B₀ := fun y hy => by
        rw [closure_ball y₀ (half_pos hρ₀).ne'] at hy
        exact (hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (half_lt_self hρ₀)))).2
      have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
          {z | z.2.inPatch x B₀ ∧ ∀ j, chartSobolevENorm B₀ k 2
            (fun y => z.2.coord x e' y j - (γ s₀).map.coord x e' y j) < ENNReal.ofReal α} :=
        FloerBasic.core (γ s₀).map (γ s₀).weighted x B₀ isOpen_ball (isCompact_closure_ball' y₀ (ρ₀ / 2)) hBpatch n e' α hα
      have hWopen : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
          {z | z.2.inPatch x B₀ ∧ ∀ j, chartSobolevENorm B₀ k 2
            (fun y => z.2.coord x e' y j - (γ s₀).map.coord x e' y j) < ENNReal.ofReal α})) :=
        (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 D.hγ)
      have hs₀W : s₀ ∈ γ ⁻¹' (FloerStage.view ⁻¹'
          {z | z.2.inPatch x B₀ ∧ ∀ j, chartSobolevENorm B₀ k 2
            (fun y => z.2.coord x e' y j - (γ s₀).map.coord x e' y j) < ENNReal.ofReal α}) := by
        refine ⟨hBpatch, fun j => ?_⟩
        have h0 : (fun y => (γ s₀).map.coord x e' y j - (γ s₀).map.coord x e' y j) = fun _ => 0 := by
          funext y; simp
        rw [FloerStage.view, h0]
        have hjet : HasChartWeakJet B₀ k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
          fun ab _ => ⟨FloerEndMap.Topo.word_zero B₀ _, Memℒp.zero⟩
        have hle := FloerEndMap.Tube.enorm_le_jet hjet
        have hpow0 : chartJetNormPow B₀ k 2 (fun _ _ => 0) = 0 := by unfold chartJetNormPow; simp
        rw [hpow0, ENNReal.zero_rpow_of_pos (by norm_num)] at hle
        exact lt_of_le_of_lt hle (ENNReal.ofReal_pos.2 hα)
      have hpre : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀),
          ∀ j, chartSobolevENorm B₀ k 2 (fun y => (γ rs.2).map.coord x e' y j - (γ s₀).map.coord x e' y j) < ENNReal.ofReal α :=
        (continuous_snd.continuousAt.eventually (hWopen.mem_nhds hs₀W)).mono fun rs hrs => hrs.2
      refine hpre.mono fun ⟨r, s⟩ hrs j => ?_
      have hae : (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) =ᵐ[volume.restrict B₀]
          fun y => (γ s).map.coord x e' y j - (γ s₀).map.coord x e' y j := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hyl : |y 1| < D.L := (hball (ball_subset_ball (half_le_self hρ₀.le) hy)).1
        simp only [FloerCylinderMap.coord, FloerCylinderMap.outward, ↓reduceIte]
        change e' (extChartAt T.I x (cutoffRaw D r s ((y 0 : FloerTime), y 1))) j -
          e' (extChartAt T.I x (cutoffRaw D r₀ s₀ ((y 0 : FloerTime), y 1))) j = _
        dsimp only [cutoffRaw]
        simp only [if_neg (by linarith [(abs_lt.1 hyl).2] : ¬(D.L ≤ y 1)),
          if_neg (by linarith [(abs_lt.1 hyl).1] : ¬(y 1 ≤ -D.L))]
      rw [chartSobolevENorm_congr_ae' hae]
      exact hrs j
    · have hyl : D.L ≤ |y₀ 1| := not_lt.1 hyL
      by_cases hpos : 0 ≤ y₀ 1
      · obtain ⟨B_z, hB_open, hy₀B, _, hBcont⟩ :=
          cutoffMap_core_end_cont D r₀ s₀ x n e' true y₀ (by linarith [abs_of_nonneg hpos]) (hpatch₀ hy₀)
        exact ⟨B_z, hB_open, hy₀B, hBcont⟩
      · set z₀ := FloerBridge.reflIso false y₀
        have hz₀1 : D.L - 1 < z₀ 1 := by
          simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]; linarith [abs_of_neg (not_le.1 hpos)]
        have hz₀_src : (cutoffMap D r₀ s₀).outward false z₀ ∈ (extChartAt T.I x).source := by
          have heq : (cutoffMap D r₀ s₀).outward false z₀ = (cutoffMap D r₀ s₀).outward true y₀ := by
            simp [z₀, FloerCylinderMap.outward, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          rw [heq]; exact hpatch₀ hy₀
        obtain ⟨B_z, hB_open, hz₀B, _, hBcont⟩ := cutoffMap_core_end_cont D r₀ s₀ x n e' false z₀ hz₀1 hz₀_src
        set B₁ := FloerBridge.reflIso false ⁻¹' B_z
        have hB₁_open : IsOpen B₁ := hB_open.preimage (FloerBridge.reflIso false).continuous
        have hB₁_pre : FloerBridge.reflIso false ⁻¹' B₁ = B_z := by ext y; simp [B₁, refl_involutive']
        refine ⟨B₁, hB₁_open, hz₀B, fun α hα => ?_⟩
        refine (hBcont α hα).mono fun ⟨r, s⟩ hrs j => ?_
        have hsob_z : IsChartSobolev B_z k 2
            (fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward false y)) j -
              e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward false y)) j) := by
          have hfin : chartSobolevENorm B_z k 2
              (fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward false y)) j -
                e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward false y)) j) < ⊤ :=
            (hrs j).trans ENNReal.ofReal_lt_top
          unfold chartSobolevENorm at hfin
          have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          rw [h2] at hfin
          have hpow_lt : chartSobolevNormPow B_z k 2
              (fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward false y)) j -
                e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward false y)) j) < ⊤ := by
            by_contra htop
            rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hfin
            exact lt_irrefl ⊤ hfin
          unfold chartSobolevNormPow at hpow_lt
          rw [iInf_lt_iff] at hpow_lt; obtain ⟨G, hpow_lt⟩ := hpow_lt
          rw [iInf_lt_iff] at hpow_lt; exact ⟨G, hpow_lt.1⟩
        have hae_B₁ : (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) =ᵐ[volume.restrict B₁]
            fun y => e' (extChartAt T.I x ((cutoffMap D r s).outward false (FloerBridge.reflIso false y))) j -
              e' (extChartAt T.I x ((cutoffMap D r₀ s₀).outward false (FloerBridge.reflIso false y))) j := by
          refine Eventually.of_forall fun y => ?_
          simp [FloerCylinderMap.coord, FloerCylinderMap.outward, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
        rw [chartSobolevENorm_congr_ae' hae_B₁]
        have hrefl := chartSobolevENorm_reflect_le' hB₁_open (by rw [hB₁_pre]; exact hsob_z)
        rw [hB₁_pre] at hrefl
        exact lt_of_le_of_lt hrefl (hrs j)
  choose B hBopen hyB hBcont using hloc_cont
  obtain ⟨F, hFcov⟩ := hVc.elim_finite_subcover (fun q : closure V => B q.1 q.2)
    (fun q => hBopen q.1 q.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
  have hVcov : V ⊆ ⋃ q : F, B q.1.1 q.1.2 := fun y hy => by
    obtain ⟨q, hqF, hyq⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨q, hqF⟩, hyq⟩
  set M_cov : ℝ := ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) + 1
  have hM_cov_pos : 0 < M_cov := by dsimp [M_cov]; positivity
  have hall_B : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 (r₀, s₀), ∀ q : F, ∀ j : Fin n,
      chartSobolevENorm (B q.1.1 q.1.2) k 2
        (fun y => (cutoffMap D rs.1 rs.2).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) <
        ENNReal.ofReal (ε' / M_cov) := by
    rw [Filter.eventually_all]
    intro q; exact hBcont q.1.1 q.1.2 (ε' / M_cov) (div_pos hε' hM_cov_pos)
  filter_upwards [hpatch_nhds, hall_B] with ⟨r, s⟩ hpatch_rs hB_rs
  refine ⟨hpatch_rs, fun j => ?_⟩
  have hsob_diff1 : IsChartSobolev V k 2 (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) :=
    FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
      ((cutoffMap_weighted D r s).1 x V hV hVc hpatch_rs n e' j)
      ((cutoffMap_weighted D r₀ s₀).1 x V hV hVc hpatch₀ n e' j)
  have hsob_diff2 : IsChartSobolev V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) :=
    FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
      ((cutoffMap_weighted D r₀ s₀).1 x V hV hVc hpatch₀ n e' j)
      (ha.1 x V hV hVc ha_patch n e' j)
  have hcov_bd : chartSobolevENorm V k 2 (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) ≤
      ENNReal.ofReal ε' := by
    have h1 := enorm_le_sum_cover hV (fun q : F => hBopen q.1.1 q.1.2) hVcov hsob_diff1
    refine h1.trans ?_
    have hsum : ∑ q : F, chartSobolevENorm (B q.1.1 q.1.2) k 2
        (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) ≤
        (F.card : ℝ≥0∞) * ENNReal.ofReal (ε' / M_cov) := by
      calc ∑ q : F, _ ≤ ∑ _q : F, ENNReal.ofReal (ε' / M_cov) := Finset.sum_le_sum fun q _ => (hB_rs q j).le
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (ε' / M_cov) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ((chartMultiIndices k).card : ℝ≥0∞) * ∑ q : F, _
        ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ((F.card : ℝ≥0∞) * ENNReal.ofReal (ε' / M_cov)) :=
          mul_le_mul_left' hsum _
      _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * (F.card : ℝ) * (ε' / M_cov)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ε' := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hle : ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) ≤ M_cov := by dsimp [M_cov]; linarith
          calc ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) * (ε' / M_cov)
              ≤ M_cov * (ε' / M_cov) := mul_le_mul_of_nonneg_right hle (div_pos hε' hM_cov_pos).le
            _ = ε' := mul_div_cancel₀ _ hM_cov_pos.ne'
  have hsplit : (fun y => (cutoffMap D r s).coord x e' y j - a.coord x e' y j) =
      fun y => ((cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) +
        ((cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) := by ext y; ring
  change chartSobolevENorm V k 2 (fun y => (cutoffMap D r s).coord x e' y j - a.coord x e' y j) < ENNReal.ofReal ε
  rw [hsplit]
  calc chartSobolevENorm V k 2 _
      ≤ chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) +
          chartSobolevENorm V k 2 (fun y => (cutoffMap D r s).coord x e' y j - (cutoffMap D r₀ s₀).coord x e' y j) :=
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_add hV hsob_diff2 hsob_diff1
    _ ≤ chartSobolevENorm V k 2 (fun y => (cutoffMap D r₀ s₀).coord x e' y j - a.coord x e' y j) + ENNReal.ofReal ε' :=
        add_le_add_left hcov_bd _
    _ < ENNReal.ofReal ε := hmargin_lt j

/-- Step 3: Given a continuous constant-path loop `γ` based at an end-constant map `u₀` (outside
`S₀`), construct a continuous 2D homotopy fixing `P₀` and fixing `u₀` wherever `(γ s).map = u₀`,
ending at a uniformly end-constant loop of maps (outside `S₁`). -/
theorem cutoffLoop_homotopy {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (P₀ : FloerCylinderPath T p q) (hsmall : P₀.admissible k δ)
    (hleft : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus)
    (hright : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus)
    (u₀ : FloerCylinderMap T p q) (S₀ : ℝ)
    (hu₀_const : ∀ y : PlaneCoord, S₀ ≤ |y 1| →
      u₀.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (_hγ_path : ∀ s : unitInterval, (γ s).path = P₀) :
    ∃ (S₁ : ℝ) (_ : max S₀ 1 ≤ S₁)
      (Γ : unitInterval × unitInterval → FloerStage T p q k δ R),
      @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) Γ ∧
      (∀ r s : unitInterval, (Γ (r, s)).path = P₀) ∧
      (∀ s : unitInterval, (Γ (0, s)).map = (γ s).map) ∧
      (∀ r s : unitInterval, (γ s).map = u₀ → (Γ (r, s)).map = u₀) ∧
      (∀ (s : unitInterval) (y : PlaneCoord), S₁ ≤ |y 1| →
        (Γ (1, s)).map.outward true y =
          if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hk4 : 4 ≤ k := by have := hsmall.1; omega
  have hδ0 : 0 ≤ δ := hsmall.2.1.le
  choose A _ _ _ using (γ 0).weighted.2
  have hρ_ex : ∀ b : Bool, ∃ ρ > 0, ∀ (t : FloerTime) (v : Fin (A b).n → ℝ),
      ‖v‖ ≤ ρ → v ∈ (A b).dom t := by
    intro b
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Fin (A b).n → ℝ))) :=
      isCompact_Icc.prod isCompact_singleton
    have hKsub : Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Fin (A b).n → ℝ)) ⊆
        {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime)} := by
      rintro ⟨t, v⟩ ⟨_, hv⟩; dsimp only at hv ⊢; rw [Set.mem_singleton_iff.1 hv]; exact (A b).zero _
    obtain ⟨ρ₁, hρ₁, hthick⟩ := hK.exists_thickening_subset_open (A b).openDom hKsub
    refine ⟨ρ₁ / 2, half_pos hρ₁, fun t v hv => ?_⟩
    obtain ⟨t', ht'0, ht'1, rfl⟩ : ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧ (t' : FloerTime) = t := by
      induction t using QuotientAddGroup.induction_on with
      | H r => exact ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le, coe_fract_time r⟩
    have hmem : (t', v) ∈ thickening ρ₁ (Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Fin (A b).n → ℝ))) := by
      rw [mem_thickening_iff]
      refine ⟨(t', 0), ⟨⟨ht'0, ht'1⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt hρ₁ (lt_of_le_of_lt hv (half_lt_self hρ₁))
    exact hthick hmem
  choose ρ hρ_pos hρ_dom using hρ_ex
  obtain ⟨L, hL_ge, hL_unif⟩ := uniform_tube_of_loop γ hγ A ρ hρ_pos S₀
  have hL_ge2 : 2 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_geS₀ : S₀ + 2 ≤ L := (le_max_left _ _).trans hL_ge
  let D : CutoffData γ := ⟨hk4, hδ0, hγ, A, ρ, hρ_pos, hρ_dom, L, hL_ge2, hL_unif⟩
  let Γ : unitInterval × unitInterval → FloerStage T p q k δ R := fun rs =>
    ⟨P₀, hsmall, cutoffMap D rs.1 rs.2, cutoffMap_weighted D rs.1 rs.2, hleft, hright⟩
  have hΓ_cont : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R)
      inferInstance (FloerStage.standard T p q k δ R) Γ := by
    rw [← FloerEndMap.Topo.stage_topology_eq A (L + 1) (by linarith)]
    unfold FloerStage.topology
    rw [continuous_induced_rng, continuous_generateFrom_iff]
    rintro S hS
    cases hS with
    | h a x j K hc hv ε hε =>
      by_cases hp : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (P₀.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
      · convert isOpen_univ; ext rs; exact iff_true_intro hp
      · convert isOpen_empty; ext rs; exact iff_false_intro hp
    | j a x v j K hc hv ε hε =>
      by_cases hp : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (P₀.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
      · convert isOpen_univ; ext rs; exact iff_true_intro hp
      · convert isOpen_empty; ext rs; exact iff_false_intro hp
    | tail a ha b B hB N hN hEnd ε hε =>
      have hBeq : B = A b := Set.mem_singleton_iff.1 hB
      subst hBeq
      exact cutoffMap_tail_open D a b N hN ε hε
    | core a ha x V hV hVc ha_patch n e' ε hε =>
      exact cutoffMap_core_open D a ha x V hV hVc ha_patch n e' ε hε
  have hu₁_zero : ∀ s, cutoffMap D 0 s = (γ s).map := fun s => by
    cases hs : (γ s).map with | mk su sneg spos =>
    have heq : (cutoffMap D 0 s).u = su := by
      ext ⟨t, x⟩; change cutoffRaw D 0 s (t, x) = su (t, x); dsimp only [cutoffRaw]
      by_cases h1 : L ≤ x
      · rw [if_pos h1]; simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
        have hin := (cutoffData_in_u D true s t x (by linarith)).1; rw [hs] at hin ⊢
        exact ((A true).exp_log t _ hin).2
      · by_cases h2 : x ≤ -L
        · rw [if_neg h1, if_pos h2]; simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
          have hin := (cutoffData_in_u D false s t (-x) (by linarith)).1
          simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, hs] at hin ⊢
          exact ((A false).exp_log t _ hin).2
        · rw [if_neg h1, if_neg h2, hs]
    cases hu : cutoffMap D 0 s; rw [hu] at heq; simp only at heq; subst heq; rfl
  have hu₁_base : ∀ r s, (γ s).map = u₀ → cutoffMap D r s = u₀ := fun r s hsu => by
    cases hu0 : u₀ with | mk u0u u0neg u0pos =>
    have heq : (cutoffMap D r s).u = u0u := by
      ext ⟨t, x⟩; change cutoffRaw D r s (t, x) = u0u (t, x); dsimp only [cutoffRaw]; rw [hsu, hu0]
      induction t using QuotientAddGroup.induction_on with
      | H t₀ =>
        by_cases h1 : L ≤ x
        · rw [if_pos h1]
          have hpt : u0u ((t₀ : FloerTime), x) = p.loop (t₀ : FloerTime) := by
            have hc := hu₀_const (FloerEndMap.Tube.pt t₀ x) (by
              simp only [FloerEndMap.Tube.pt_one, abs_of_nonneg (by linarith : 0 ≤ x)]; linarith)
            simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
              ↓reduceIte, if_pos (by linarith : 0 ≤ x), hu0] at hc
            exact hc
          rw [hpt]
          change (A true).exp (t₀ : FloerTime)
            ((1 - (r : ℝ) * cutoffChi L x) • (A true).log (t₀ : FloerTime) ((floerOrbitAt p q true).loop (t₀ : FloerTime))) =
            (floerOrbitAt p q true).loop (t₀ : FloerTime)
          rw [(A true).log_center, smul_zero, (A true).center]
        · by_cases h2 : x ≤ -L
          · rw [if_neg h1, if_pos h2]
            have hpt : u0u ((t₀ : FloerTime), x) = q.loop (t₀ : FloerTime) := by
              have hc := hu₀_const (FloerEndMap.Tube.pt t₀ x) (by
                simp only [FloerEndMap.Tube.pt_one, abs_of_neg (by linarith : x < 0)]; linarith)
              simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
                ↓reduceIte, if_neg (by linarith : ¬(0 ≤ x)), hu0] at hc
              exact hc
            rw [hpt]
            change (A false).exp (t₀ : FloerTime)
              ((1 - (r : ℝ) * cutoffChi L (-x)) • (A false).log (t₀ : FloerTime) ((floerOrbitAt p q false).loop (t₀ : FloerTime))) =
              (floerOrbitAt p q false).loop (t₀ : FloerTime)
            rw [(A false).log_center, smul_zero, (A false).center]
          · rw [if_neg h1, if_neg h2]
    cases hu : cutoffMap D r s; rw [hu] at heq; simp only at heq; subst heq; rfl
  have hu₁_one_const : ∀ (s : unitInterval) (y : PlaneCoord), L + 1 ≤ |y 1| →
      (cutoffMap D 1 s).outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
    intro s y hy; change cutoffRaw D 1 s ((y 0 : FloerTime), y 1) = _
    by_cases hpos : 0 ≤ y 1
    · rw [if_pos hpos, cutoffRaw_pos D 1 s _ _ (by rw [abs_of_nonneg hpos] at hy; linarith),
        cutoffChi_one (by rwa [abs_of_nonneg hpos] at hy)]
      dsimp only [D]
      simp [(A true).center, floerOrbitAt]
    · rw [if_neg hpos, cutoffRaw_neg D 1 s _ _ (by rw [abs_of_neg (not_le.1 hpos)] at hy; linarith),
        cutoffChi_one (by rwa [abs_of_neg (not_le.1 hpos)] at hy)]
      dsimp only [D]
      simp [(A false).center, floerOrbitAt]
  exact ⟨L + 1, max_le (by linarith) (by linarith), Γ, hΓ_cont,
    fun _ _ => rfl, hu₁_zero, hu₁_base, hu₁_one_const⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
