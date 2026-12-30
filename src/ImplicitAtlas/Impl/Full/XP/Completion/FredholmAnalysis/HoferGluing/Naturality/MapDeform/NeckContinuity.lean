import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckStageCore

/-!
# Continuity for a family of logarithms supported on the short neck

Generalization of ChoiceIndep.Tube.Ctrl.Anal.continuous_neckDeformStage.
Only joint continuity and convergence in the fixed neck box are needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped Manifold ContDiff ENNReal


variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

def neckSub {A : FloerTube q} {ρ : ℝ} (u v : NeckLogVec A k ρ) : NeckLogVec A k (ρ+ρ) where
  val := fun y => u.val y - v.val y
  cont := u.cont.sub v.cont
  periodic := fun y => by dsimp only; rw [u.periodic y,v.periodic y]
  supp := fun y hy => by dsimp only; rw [u.supp y hy,v.supp y hy,sub_zero]
  norm_le := fun y => (norm_sub_le _ _).trans (by linarith [u.norm_le y,v.norm_le y])
  sobolev := fun j => isChartSobolev_sub_neck isOpen_neckBox (u.sobolev j) (v.sobolev j)

theorem continuous_neck (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q)
    (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t)
    (v : unitInterval → NeckLogVec A₁ k ρ)
    (hjoint_v : Continuous (fun p : unitInterval × PlaneCoord => (v p.1).val p.2))
    (hconv : ∀ t₀ : unitInterval, ∀ j : Fin A₁.n, Tendsto
      (fun t => chartSobolevENorm neckBox k 2 (fun y => (v t).val y j - (v t₀).val y j))
      (𝓝 t₀) (𝓝 0)) :
    @Continuous unitInterval (FloerStage T q q k δ 0) inferInstance
      (FloerStage.standard T q q k δ 0) (fun t => mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v t)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  have htop_eq := (floerTopologyAnalysis T q q k δ).2 0 (fun b => match b with | true => A₁ | false => A₁) 2 (by norm_num)
  rw [← htop_eq, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h a x j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((constOrbitStage m₁ A₁).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | j a x u j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((constOrbitStage m₁ A₁).path.jCoord x u) y -
          iteratedFDeriv ℝ j (a.jCoord x u) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | tail a _ b B hB N hN _ ε _ =>
    cases b with
    | true =>
      have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
      subst B
      have heq_pred : ∀ τ : unitInterval,
          ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.inTube true A₁ N ∧
            FloerTailBound k δ N (fun y => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.logAt true A₁ y - a.logAt true A₁ y)
              (ENNReal.ofReal (ε ^ 2))) ↔
          ((constOrbitStage m₁ A₁).map.inTube true A₁ N ∧
            FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y)
              (ENNReal.ofReal (ε ^ 2))) := fun τ => by
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.outward true y = (constOrbitStage m₁ A₁).map.outward true y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ ρ hρ_pos hρ_dom (v τ) (y 0 : FloerTime)
            (by simp only [↓reduceIte, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine and_congr ⟨fun h y hy => by
          change (constOrbitStage m₁ A₁).map.outward true y ∈ A₁.image (y 0 : FloerTime)
          rw [← heq_out y hy]; exact h y hy,
          fun h y hy => by
          change (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.outward true y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact h y hy⟩ ?_
        have hae : ∀ i, (fun y => ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.logAt true A₁ y - a.logAt true A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => ((constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y) i) := fun i => by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        constructor <;> rintro ⟨G, hG, hlt⟩ <;> refine ⟨G, fun i ab hab => ?_, hlt⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).1 (hG i ab hab).1, (hG i ab hab).2⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      rcases Classical.em ((constOrbitStage m₁ A₁).map.inTube true A₁ N ∧
          FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y)
            (ENNReal.ofReal (ε ^ 2))) with hp | hp
      · convert isOpen_univ; ext τ; exact (heq_pred τ).trans (iff_true_intro hp)
      · convert isOpen_empty; ext τ; exact (heq_pred τ).trans (iff_false_intro hp)
    | false =>
      have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
      subst B
      have heq_pred : ∀ τ : unitInterval,
          ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.inTube false A₁ N ∧
            FloerTailBound k δ N (fun y => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.logAt false A₁ y - a.logAt false A₁ y)
              (ENNReal.ofReal (ε ^ 2))) ↔
          ((constOrbitStage m₁ A₁).map.inTube false A₁ N ∧
            FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y)
              (ENNReal.ofReal (ε ^ 2))) := fun τ => by
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.outward false y = (constOrbitStage m₁ A₁).map.outward false y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ ρ hρ_pos hρ_dom (v τ) (y 0 : FloerTime)
            (by simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine and_congr ⟨fun h y hy => by
          change (constOrbitStage m₁ A₁).map.outward false y ∈ A₁.image (y 0 : FloerTime)
          rw [← heq_out y hy]; exact h y hy,
          fun h y hy => by
          change (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.outward false y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact h y hy⟩ ?_
        have hae : ∀ i, (fun y => ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.logAt false A₁ y - a.logAt false A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => ((constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y) i) := fun i => by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        constructor <;> rintro ⟨G, hG, hlt⟩ <;> refine ⟨G, fun i ab hab => ?_, hlt⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).1 (hG i ab hab).1, (hG i ab hab).2⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      rcases Classical.em ((constOrbitStage m₁ A₁).map.inTube false A₁ N ∧
          FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y)
            (ENNReal.ofReal (ε ^ 2))) with hp | hp
      · convert isOpen_univ; ext τ; exact (heq_pred τ).trans (iff_true_intro hp)
      · convert isOpen_empty; ext τ; exact (heq_pred τ).trans (iff_false_intro hp)
  | core a ha x U hU hUc haU n e ε hε =>
    have hjoint_out : Continuous (fun p : unitInterval × PlaneCoord => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v p.1)).map.outward true p.2) := by
      have heq : (fun p : unitInterval × PlaneCoord => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v p.1)).map.outward true p.2) =
          fun p => A₁.exp (p.2 0 : FloerTime) ((v p.1).val p.2) := by
        ext p; exact mkNeckMap_outward_true A₁ ρ hρ_pos hρ_dom (v p.1) p.2
      rw [heq]
      exact A₁.smoothExp.continuousOn.comp_continuous
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hjoint_v)
        fun p => hρ_dom _ _ (((v p.1).norm_le p.2).trans (by linarith [hρ_pos]))
    rw [isOpen_iff_mem_nhds]
    intro τ₀ ⟨hpatch₀, hnorm₀⟩
    have hev_patch : ∀ᶠ τ : unitInterval in 𝓝 τ₀, (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.inPatch x U :=
      hUc.eventually_forall_of_forall_eventually fun y hy =>
        ((isOpen_extChartAt_source x).preimage hjoint_out).mem_nhds (hpatch₀ hy)
    -- Local ball continuity at each `y₀ ∈ closure U` using `comp_enorm_tendsto`
    have hball_ex : ∀ y₀ ∈ closure U, ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
        Tendsto (fun τ : unitInterval =>
          chartSobolevENorm (ball y₀ rad) k 2
            (fun y => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e y i - (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e y i))
          (𝓝 τ₀) (𝓝 0) := by
      intro y₀ hy₀
      let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
        {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
      have hW : IsOpen W :=
        A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
      let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
        fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
      have hΦ : ContDiffOn ℝ ∞ Φ W := by
        have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
          A₁.smoothExp.mono fun _ hz => hz.1
        have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
          (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
            (fun _ hz => by simpa [extChartAt_source] using hz.2)
        exact e.contDiff.comp_contDiffOn (by
          have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
          simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
      let F_log : unitInterval × PlaneCoord → ℝ × (Fin A₁.n → ℝ) :=
        fun p => (p.2 0, (v p.1).val p.2)
      have hF_cont : Continuous F_log :=
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hjoint_v
      have hmemW0 : F_log (τ₀, y₀) ∈ W := by
        refine ⟨hρ_dom _ _ (((v τ₀).norm_le y₀).trans (by linarith [hρ_pos])), ?_⟩
        rw [← mkNeckMap_outward_true A₁ ρ hρ_pos hρ_dom (v τ₀) y₀]
        exact hpatch₀ hy₀
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hF_cont) (τ₀, y₀) hmemW0
      let δτ : ℝ := r₁ / 2
      let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
      let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
      have hU₀c : IsCompact (closure U₀) := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
      have hBU : IsChartRelCompact B₀ U₀ :=
        ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _, fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      let K : Set (ℝ × (Fin A₁.n → ℝ)) := F_log '' (closedBall τ₀ δτ ×ˢ closure U₀)
      have hK_comp : IsCompact K := ((isCompact_closedBall τ₀ δτ).prod hU₀c).image hF_cont
      have hKW : K ⊆ W := by
        rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy⟩, rfl⟩
        rw [closure_ball y₀ (by positivity)] at hy
        refine hball (Metric.mem_ball.2 ?_)
        rw [Prod.dist_eq]
        exact max_lt ((mem_closedBall.1 hτ).trans_lt (by dsimp [δτ]; linarith))
          ((mem_closedBall.1 hy).trans_lt (by linarith))
      obtain ⟨_, _, hsob_U₀⟩ := NeckLogVec.sobolev_and_enorm_le (A₁ := A₁) (k := k) (ρ := ρ) isOpen_ball hU₀c
      refine ⟨r₁ / 4, by positivity, fun i => ?_⟩
      rw [ENNReal.tendsto_nhds_zero]
      intro ε' hε'
      let εr : ℝ := if ε' = ⊤ then 1 else ε'.toReal
      have hεr_pos : 0 < εr := by dsimp [εr]; split_ifs with ht; exact zero_lt_one; exact ENNReal.toReal_pos hε'.ne' ht
      have hεr_le : ENNReal.ofReal εr ≤ ε' := by dsimp [εr]; split_ifs with ht; rw [ht]; exact le_top; rw [ENNReal.ofReal_toReal ht]
      obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball hU₀c isOpen_ball hBU
        hW hK_comp hKW Φ hΦ (v τ₀).val (v τ₀).cont.continuousOn
        (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩)
        (fun j => (hsob_U₀ (v τ₀) j).1) hεr_pos

      have hsum : Tendsto (fun t => ∑ j : Fin A₁.n, chartSobolevENorm U₀ k 2
          (fun y => (v t).val y j - (v τ₀).val y j)) (𝓝 τ₀) (𝓝 0) := by
        obtain ⟨C,_,hC⟩ := NeckLogVec.sobolev_and_enorm_le (A₁ := A₁) (k := k) (ρ := ρ+ρ)
          isOpen_ball hU₀c
        have hterm : ∀ j : Fin A₁.n, Tendsto (fun t => chartSobolevENorm U₀ k 2
            (fun y => (v t).val y j - (v τ₀).val y j)) (𝓝 τ₀) (𝓝 0) := by
          intro j
          let M : ℝ≥0∞ := ((chartMultiIndices k).card : ℝ≥0∞) * C
          have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
          have hu := ENNReal.Tendsto.const_mul (hconv τ₀ j) (Or.inr hM)
          rw [mul_zero] at hu
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
            (Eventually.of_forall fun _ => zero_le _)
            (Eventually.of_forall fun t => (hC (neckSub (v t) (v τ₀)) j).2)
        simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
          (fun j _ => hterm j)
      filter_upwards [Metric.closedBall_mem_nhds τ₀ (by positivity : 0 < δτ),
        hsum.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with τ hτ_cb hclose'
      have hclose := le_of_lt hclose'
      have hbd := (hcomp (v τ).val (v τ).cont.continuousOn
        (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩) hclose).2
      have hcongr : chartSobolevENorm B₀ k 2
          (fun y => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e y i - (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e y i) =
          chartSobolevENorm B₀ k 2 (fun y => Φ (y 0, (v τ).val y) i -
            Φ (y 0, (v τ₀).val y) i) := by
        have hfn : (fun y => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e y i - (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e y i) =
            fun y => Φ (y 0, (v τ).val y) i - Φ (y 0, (v τ₀).val y) i := by
          ext y; simp only [FloerCylinderMap.coord, Φ, mkNeckStage, mkNeckMap_outward_true]
        rw [hfn]
      rw [hcongr]
      exact ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hbd.le).trans hεr_le
    choose rad hrad hrad_tend using hball_ex
    have hcov : closure U ⊆ ⋃ y : closure U, ball y.1 (rad y.1 y.2) := fun y hy =>
      Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩
    obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun y : closure U => ball y.1 (rad y.1 y.2))
      (fun _ => isOpen_ball) hcov
    letI : Fintype s := Finset.fintypeCoeSort s
    have hU_cov : U ⊆ ⋃ j : s, ball j.1.1 (rad j.1.1 j.1.2) := fun y hy => by
      obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hy))
      exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hmem⟩
    have hdiff_tend : ∀ i : Fin n, Tendsto (fun τ : unitInterval =>
        chartSobolevENorm U k 2 (fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i -
          (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := fun i => by
      have hsum_tend : Tendsto (fun τ : unitInterval =>
          ((chartMultiIndices k).card : ℝ≥0∞) * ∑ j : s,
            chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
              (fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i -
                (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := by
        have h1 : Tendsto (fun τ : unitInterval => ∑ j : s,
            chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
              (fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i -
                (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using
            tendsto_finset_sum Finset.univ fun (j : s) _ => hrad_tend j.1.1 j.1.2 i
        simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top _)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
        (Eventually.of_forall fun _ => zero_le _) ?_
      filter_upwards [hev_patch] with τ hτp
      exact enorm_le_sum_cover hU (fun _ : s => isOpen_ball) hU_cov
        (isChartSobolev_sub_neck hU ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).weighted.1 x U hU hUc hτp n e i)
          ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).weighted.1 x U hU hUc hpatch₀ n e i))
    have hev_all : ∀ᶠ τ : unitInterval in 𝓝 τ₀, ∀ i : Fin n,
        chartSobolevENorm U k 2 (fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i - a.coord x e z i) <
          ENNReal.ofReal ε := by
      rw [Filter.eventually_all]
      intro i
      have hgap_pos : 0 < ENNReal.ofReal ε - chartSobolevENorm U k 2
          (fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i - a.coord x e z i) :=
        tsub_pos_of_lt (hnorm₀ i)
      filter_upwards [hev_patch, (hdiff_tend i).eventually (isOpen_Iio.mem_nhds hgap_pos)] with τ hτp hτi
      have htri := enorm_add_le_neck hU
        (isChartSobolev_sub_neck hU ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).weighted.1 x U hU hUc hτp n e i)
          ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).weighted.1 x U hU hUc hpatch₀ n e i))
        (isChartSobolev_sub_neck hU ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).weighted.1 x U hU hUc hpatch₀ n e i)
          (ha.1 x U hU hUc haU n e i))
      have heq_f : (fun z => ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i - (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i) +
          ((mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ₀)).map.coord x e z i - a.coord x e z i)) =
          fun z => (mkNeckStage m₁ A₁ ρ hρ_pos hρ_dom (v τ)).map.coord x e z i - a.coord x e z i := by ext z; ring
      rw [heq_f] at htri
      exact lt_of_le_of_lt htri (lt_tsub_iff_right.1 hτi)
    filter_upwards [hev_patch, hev_all] with τ hτp hτa
    exact ⟨hτp, hτa⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
