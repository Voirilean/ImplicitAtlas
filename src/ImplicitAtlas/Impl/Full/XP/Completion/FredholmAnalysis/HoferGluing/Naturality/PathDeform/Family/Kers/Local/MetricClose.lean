import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.MetricContinuity

/-!
# Uniform relative continuity of `floerMetric` along a continuous `FloerStage` curve

Isolated in a minimal-import module so `T.E` typeclass synthesis stays fast and diamond-free.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_eq_gAt exists_chart_metric_bounds)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt chartForm contDiffOn_chartForm)
open scoped Manifold ContDiff Topology

section MetricUniformContinuity

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

private def metric_t2 (α : Type*) [MetricSpace α] : T2Space α := inferInstance

/-- Relative uniform closeness of `floerMetric` along a continuous `FloerStage` curve
around `t₀ : unitInterval`, valid over all `(s, x, v, w)`. -/
theorem floerMetric_uniform_close_of_stage_cont
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (t₀ : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set unitInterval, IsOpen V ∧ t₀ ∈ V ∧
      ∀ t ∈ V, ∀ (s : ℝ) (x : T.M) (v w : T.E),
        |(γ t).includeData.1.raw.floerMetric s x v w -
            (γ t₀).includeData.1.raw.floerMetric s x v w| ≤
          ε * Real.sqrt ((γ t₀).includeData.1.raw.floerMetric s x v v) *
              Real.sqrt ((γ t₀).includeData.1.raw.floerMetric s x w w) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  haveI : T2Space T.E := metric_t2 T.E
  by_cases hsub : Subsingleton T.E
  · refine ⟨Set.univ, isOpen_univ, mem_univ _, fun t _ s x v w => ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    have hw : w = 0 := Subsingleton.elim w 0
    subst hv; subst hw
    simp [FloerCylinderInput.floerMetric]
  let d : ℕ := Module.finrank ℝ T.E
  let b : Basis (Fin d) ℝ T.E := Module.finBasis ℝ T.E
  let L_repr : T.E →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  let C_rep : ℝ := (d : ℝ) * ‖L_repr‖ + 1
  have hCrep_pos : 0 < C_rep := by positivity
  have hCrep : ∀ v : T.E, ∑ i : Fin d, |b.repr v i| ≤ C_rep * ‖v‖ := by
    intro v
    have h1 : ∑ i : Fin d, |b.repr v i| ≤ ∑ _i : Fin d, ‖L_repr v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ‖L_repr v i‖ ≤ ‖L_repr v‖ := norm_le_pi_norm (L_repr v) i
      simpa only [Real.norm_eq_abs, L_repr, LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe, Basis.equivFun_apply] using hi
    have h2 : (∑ _i : Fin d, ‖L_repr v‖) = (d : ℝ) * ‖L_repr v‖ := by
      simp [Finset.sum_const, Finset.card_fin]
    have h3 : ‖L_repr v‖ ≤ ‖L_repr‖ * ‖v‖ := L_repr.le_opNorm v
    calc ∑ i : Fin d, |b.repr v i|
        ≤ (d : ℝ) * ‖L_repr v‖ := h1.trans_eq h2
      _ ≤ (d : ℝ) * (‖L_repr‖ * ‖v‖) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)
      _ = ((d : ℝ) * ‖L_repr‖) * ‖v‖ := by ring
      _ ≤ C_rep * ‖v‖ := by dsimp only [C_rep]; nlinarith [norm_nonneg v]
  let F₀ : FloerCylinderInput := (γ t₀).includeData.1.raw
  have hlocal : ∀ a : T.M, ∃ (W_M : Set T.M) (V_t : Set unitInterval),
      IsOpen W_M ∧ a ∈ W_M ∧ IsOpen V_t ∧ t₀ ∈ V_t ∧
      ∀ t ∈ V_t, ∀ (s : ℝ) (x : T.M), x ∈ W_M → ∀ (v w : T.E),
        |(γ t).includeData.1.raw.floerMetric s x v w - F₀.floerMetric s x v w| ≤
          ε * Real.sqrt (F₀.floerMetric s x v v) * Real.sqrt (F₀.floerMetric s x w w) := by
    intro a
    let c := extChartAt T.I a
    have ha_t : c a ∈ c.target := c.map_source (mem_extChartAt_source a)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := T.I) a) (c a) ha_t
    let K_E : Set T.E := Metric.closedBall (c a) (r / 2)
    have hKE_comp : IsCompact K_E := isCompact_closedBall _ _
    have hKE_sub : K_E ⊆ c.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    let W_M : Set T.M := c.source ∩ c ⁻¹' Metric.ball (c a) (r / 2)
    have hWM_open : IsOpen W_M :=
      (continuousOn_extChartAt (I := T.I) a).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := T.I) a) Metric.isOpen_ball
    have ha_WM : a ∈ W_M := ⟨mem_extChartAt_source a, by simp [hr_pos]⟩
    obtain ⟨c_lo, _, hclo_pos, _, hbd_g⟩ := exists_chart_metric_bounds (γ t₀) a hKE_comp hKE_sub
    have hcf_bd : ∃ M_ω : ℝ, 0 < M_ω ∧ ∀ y ∈ K_E, ∀ u₁ u₂ : T.E,
        |chartForm F₀ a y u₁ u₂| ≤ M_ω * ‖u₁‖ * ‖u₂‖ := by
      have hentry : ∀ i j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K_E, |chartForm F₀ a y (b i) (b j)| ≤ C := by
        intro i j
        have hc : ContinuousOn (fun y : T.E => chartForm F₀ a y (b i) (b j)) K_E :=
          (((contDiffOn_chartForm F₀ a).continuousOn.mono hKE_sub).clm_apply continuousOn_const).clm_apply
            continuousOn_const
        obtain ⟨C, hC⟩ := hKE_comp.exists_bound_of_continuousOn hc
        refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
        have h1 := hC y hy
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      choose Cij hCij0 hCij using hentry
      let M₀ : ℝ := ∑ i : Fin d, ∑ j : Fin d, Cij i j
      have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCij0 i j
      refine ⟨(M₀ + 1) * C_rep * C_rep, by positivity, fun y hy u₁ u₂ => ?_⟩
      have hu₁ : u₁ = ∑ i : Fin d, b.repr u₁ i • b i := (b.sum_repr u₁).symm
      have hu₂ : u₂ = ∑ j : Fin d, b.repr u₂ j • b j := (b.sum_repr u₂).symm
      have hexp : chartForm F₀ a y u₁ u₂ =
          ∑ i : Fin d, ∑ j : Fin d, (b.repr u₁ i * b.repr u₂ j) * chartForm F₀ a y (b i) (b j) := by
        conv_lhs => rw [hu₁, hu₂]
        simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      calc |∑ i : Fin d, ∑ j : Fin d, (b.repr u₁ i * b.repr u₂ j) * chartForm F₀ a y (b i) (b j)|
          ≤ ∑ i : Fin d, ∑ j : Fin d, |(b.repr u₁ i * b.repr u₂ j) * chartForm F₀ a y (b i) (b j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, (|b.repr u₁ i| * |b.repr u₂ j|) * M₀ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hle : Cij i j ≤ M₀ :=
              (Finset.single_le_sum (fun j' _ => hCij0 i j') (Finset.mem_univ j)).trans
                (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hCij0 i' j') (Finset.mem_univ i))
            exact mul_le_mul_of_nonneg_left ((hCij i j y hy).trans hle) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = M₀ * ((∑ i : Fin d, |b.repr u₁ i|) * (∑ j : Fin d, |b.repr u₂ j|)) := by
            have h1 : (∑ i : Fin d, ∑ j : Fin d, (|b.repr u₁ i| * |b.repr u₂ j|) * M₀) =
                ∑ i : Fin d, (|b.repr u₁ i| * M₀) * ∑ j : Fin d, |b.repr u₂ j| :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1, ← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ ≤ M₀ * ((C_rep * ‖u₁‖) * (C_rep * ‖u₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hCrep u₁) (hCrep u₂)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hM₀_nn
        _ ≤ (M₀ + 1) * C_rep * C_rep * ‖u₁‖ * ‖u₂‖ := by
            have : 0 ≤ C_rep * C_rep * ‖u₁‖ * ‖u₂‖ := by positivity
            nlinarith
    obtain ⟨M_ω, hMω_pos, hMω⟩ := hcf_bd
    let η : ℝ := ε * c_lo / (M_ω * C_rep)
    have hη_pos : 0 < η := by positivity
    let K_sE : Set (ℝ × T.E) := Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ K_E
    have hKsE_comp : IsCompact K_sE := isCompact_Icc.prod hKE_comp
    have hKsE_tgt : ∀ z ∈ K_sE, z.2 ∈ c.target := fun z hz => hKE_sub hz.2
    let U_i : Fin d → Set unitInterval := fun i =>
      {t | ∀ z ∈ K_sE,
        ‖iteratedFDeriv ℝ 0 ((γ t).path.jCoord a (b i)) z -
            iteratedFDeriv ℝ 0 ((γ t₀).path.jCoord a (b i)) z‖ < η}
    have hUi_open : ∀ i : Fin d, IsOpen (U_i i) := fun i => by
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
      have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
          {z : FloerPair T p q | ∀ y ∈ K_sE,
            ‖iteratedFDeriv ℝ 0 (z.1.jCoord a (b i)) y -
                iteratedFDeriv ℝ 0 ((γ t₀).path.jCoord a (b i)) y‖ < η} :=
        FloerBasic.j (γ t₀).path a (b i) 0 K_sE hKsE_comp hKsE_tgt η hη_pos
      have hop_pair : IsOpen
          {z : FloerPair T p q | ∀ y ∈ K_sE,
            ‖iteratedFDeriv ℝ 0 (z.1.jCoord a (b i)) y -
                iteratedFDeriv ℝ 0 ((γ t₀).path.jCoord a (b i)) y‖ < η} :=
        TopologicalSpace.isOpen_generateFrom_of_mem hbas
      letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
      have hop_st : IsOpen
          ((FloerStage.view (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R)) ⁻¹'
            {z : FloerPair T p q | ∀ y ∈ K_sE,
              ‖iteratedFDeriv ℝ 0 (z.1.jCoord a (b i)) y -
                  iteratedFDeriv ℝ 0 ((γ t₀).path.jCoord a (b i)) y‖ < η}) := by
        change @IsOpen (FloerStage T p q k δ R) (FloerStage.standard T p q k δ R) _
        unfold FloerStage.standard
        exact isOpen_induced hop_pair
      exact hop_st.preimage hγ
    have ht₀_Ui : ∀ i : Fin d, t₀ ∈ U_i i := fun i z _ => by simp [hη_pos]
    let V_t : Set unitInterval := ⋂ i : Fin d, U_i i
    have hVt_open : IsOpen V_t := isOpen_iInter_of_finite hUi_open
    have ht₀_Vt : t₀ ∈ V_t := Set.mem_iInter.mpr ht₀_Ui
    refine ⟨W_M, V_t, hWM_open, ha_WM, hVt_open, ht₀_Vt, fun t ht s x hx v w => ?_⟩
    let Ft : FloerCylinderInput := (γ t).includeData.1.raw
    have hx_src : x ∈ c.source := hx.1
    have hy_KE : c x ∈ K_E := Metric.ball_subset_closedBall hx.2
    let s' : ℝ := max (-(R : ℝ)) (min (R : ℝ) s)
    have hs'_mem : s' ∈ Set.Icc (-(R : ℝ)) (R : ℝ) :=
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
    have hclamp : ∀ u : unitInterval, (γ u).path.J s = (γ u).path.J s' := fun u => by
      by_cases hhi : (R : ℝ) ≤ s
      · have hs' : s' = (R : ℝ) := by
          dsimp [s']; rw [min_eq_left hhi, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R])]
        rw [hs', ((γ u).right s hhi).2, ((γ u).right (R : ℝ) le_rfl).2]
      · by_cases hlo : s ≤ -(R : ℝ)
        · have hs' : s' = -(R : ℝ) := by
            dsimp [s']; rw [min_eq_right (by linarith), max_eq_left hlo]
          rw [hs', ((γ u).left s hlo).2, ((γ u).left (-(R : ℝ)) le_rfl).2]
        · have hs' : s' = s := by
            dsimp [s']; rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
          rw [hs']
    have hFm_eq : ∀ u : unitInterval, ∀ v₁ w₁ : T.E,
        (γ u).includeData.1.raw.floerMetric s x v₁ w₁ =
          (γ u).includeData.1.raw.floerMetric s' x v₁ w₁ := fun u v₁ w₁ => by
      simp only [FloerCylinderInput.floerMetric]
      change T.σ.omega x v₁ (((γ u).path.J s).endo x w₁) =
        T.σ.omega x v₁ (((γ u).path.J s').endo x w₁)
      rw [hclamp u]
    rw [hFm_eq t v w, hFm_eq t₀ v w, hFm_eq t₀ v v, hFm_eq t₀ w w]
    let v' : T.E := T.toCoords a x v
    let w' : T.E := T.toCoords a x w
    rw [floerMetric_eq_gAt Ft s' a x hx_src v w, floerMetric_eq_gAt F₀ s' a x hx_src v w,
      floerMetric_eq_gAt F₀ s' a x hx_src v v, floerMetric_eq_gAt F₀ s' a x hx_src w w]
    change |gAt Ft s' a (c x) v' w' - gAt F₀ s' a (c x) v' w'| ≤
      ε * Real.sqrt (gAt F₀ s' a (c x) v' v') * Real.sqrt (gAt F₀ s' a (c x) w' w')
    let Jt : T.E →L[ℝ] T.E := Ft.complexAt s' a (c x)
    let J0 : T.E →L[ℝ] T.E := F₀.complexAt s' a (c x)
    have hdiff_eq : gAt Ft s' a (c x) v' w' - gAt F₀ s' a (c x) v' w' =
        chartForm F₀ a (c x) v' (Jt w' - J0 w') := by
      change chartForm F₀ a (c x) v' (Jt w') - chartForm F₀ a (c x) v' (J0 w') =
        chartForm F₀ a (c x) v' (Jt w' - J0 w')
      rw [← map_sub]
    rw [hdiff_eq]
    have hJ_basis : ∀ i : Fin d, ‖Jt (b i) - J0 (b i)‖ ≤ η := by
      intro i
      have hi := Set.mem_iInter.mp ht i (s', c x) ⟨hs'_mem, hy_KE⟩
      have h0 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 ((γ t).path.jCoord a (b i)) (s', c x) -
          iteratedFDeriv ℝ 0 ((γ t₀).path.jCoord a (b i)) (s', c x)) Fin.elim0
      simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
      exact h0.trans (le_of_lt hi)
    have hJ_diff : ‖Jt w' - J0 w'‖ ≤ η * (C_rep * ‖w'‖) := by
      have hw_exp : w' = ∑ i : Fin d, b.repr w' i • b i := (b.sum_repr w').symm
      have hlin : Jt w' - J0 w' =
          ∑ i : Fin d, b.repr w' i • (Jt (b i) - J0 (b i)) := by
        conv_lhs => rw [hw_exp]
        simp only [map_sum, _root_.map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [hlin]
      calc ‖∑ i : Fin d, b.repr w' i • (Jt (b i) - J0 (b i))‖
          ≤ ∑ i : Fin d, ‖b.repr w' i • (Jt (b i) - J0 (b i))‖ :=
            norm_sum_le _ _
        _ = ∑ i : Fin d, |b.repr w' i| * ‖Jt (b i) - J0 (b i)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin d, |b.repr w' i| * η :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hJ_basis i) (abs_nonneg _)
        _ = η * ∑ i : Fin d, |b.repr w' i| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ η * (C_rep * ‖w'‖) := mul_le_mul_of_nonneg_left (hCrep w') hη_pos.le
    have hval_le : |chartForm F₀ a (c x) v' (Jt w' - J0 w')| ≤
        M_ω * ‖v'‖ * (η * (C_rep * ‖w'‖)) :=
      (hMω (c x) hy_KE v' _).trans (mul_le_mul_of_nonneg_left hJ_diff (by positivity))
    have hsqrt_v : Real.sqrt c_lo * ‖v'‖ ≤ Real.sqrt (gAt F₀ s' a (c x) v' v') := by
      have h1 := (hbd_g s' (c x) hy_KE v').1
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul hclo_pos.le, Real.sqrt_sq (norm_nonneg v')] at h2
    have hsqrt_w : Real.sqrt c_lo * ‖w'‖ ≤ Real.sqrt (gAt F₀ s' a (c x) w' w') := by
      have h1 := (hbd_g s' (c x) hy_KE w').1
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul hclo_pos.le, Real.sqrt_sq (norm_nonneg w')] at h2
    have hprod_le : c_lo * (‖v'‖ * ‖w'‖) ≤
        Real.sqrt (gAt F₀ s' a (c x) v' v') * Real.sqrt (gAt F₀ s' a (c x) w' w') := by
      have h1 := mul_le_mul hsqrt_v hsqrt_w (by positivity) (Real.sqrt_nonneg _)
      have hsq : Real.sqrt c_lo * ‖v'‖ * (Real.sqrt c_lo * ‖w'‖) = c_lo * (‖v'‖ * ‖w'‖) := by
        calc Real.sqrt c_lo * ‖v'‖ * (Real.sqrt c_lo * ‖w'‖)
            = (Real.sqrt c_lo * Real.sqrt c_lo) * (‖v'‖ * ‖w'‖) := by ring
          _ = c_lo * (‖v'‖ * ‖w'‖) := by rw [Real.mul_self_sqrt hclo_pos.le]
      rwa [hsq] at h1
    have hconst : M_ω * ‖v'‖ * (η * (C_rep * ‖w'‖)) = ε * (c_lo * (‖v'‖ * ‖w'‖)) := by
      dsimp only [η]; field_simp [hMω_pos.ne', hCrep_pos.ne']; ring
    rw [hconst] at hval_le
    exact hval_le.trans (by
      calc ε * (c_lo * (‖v'‖ * ‖w'‖))
          ≤ ε * (Real.sqrt (gAt F₀ s' a (c x) v' v') * Real.sqrt (gAt F₀ s' a (c x) w' w')) :=
            mul_le_mul_of_nonneg_left hprod_le hε.le
        _ = ε * Real.sqrt (gAt F₀ s' a (c x) v' v') * Real.sqrt (gAt F₀ s' a (c x) w' w') := by
            ring)
  choose W_M V_t hWM_open ha_WM hVt_open ht₀_Vt hbound using hlocal
  obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover W_M hWM_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, ha_WM x⟩)
  refine ⟨⋂ a ∈ S_fin, V_t a, isOpen_biInter_finset fun a _ => hVt_open a,
    Set.mem_iInter₂.mpr fun a _ => ht₀_Vt a, fun t ht s x v w => ?_⟩
  obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.mp (hS_cov (mem_univ x))
  exact hbound a t (Set.mem_iInter₂.mp ht a haS) s x hxa v w

end MetricUniformContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
