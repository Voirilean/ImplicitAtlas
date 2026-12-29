import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.TranslateCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.FarEnd

/-!
# Patch Sobolev continuity under smooth matrix multiplication + translation

Provides two reusable tools shared by `LocalStab` and `LocalPreglue`:
1. `chartSobolevNormVec_le_sum_cover`: bounds `chartSobolevNormVec U m 2 f` by a finite sum of
   `chartSobolevNormVec (B l) m 2 f` over an open cover `U ⊆ ⋃ l, B l` (no partition of unity!).
2. `tendsto_chartSobolevNormVec_mul_translate`: for a smooth parameter-dependent linear operator
   family `A : ℝ → PlaneCoord → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))`, continuous shift `c : ℝ → ℝ`,
   and fixed `W^{m,2}` vector field `F` (`4 ≤ m`), proves
   `chartSobolevNormVec B m 2 (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c t₀]))) → 0`
   as `t → t₀`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family
  (chartSobolevENorm_of_contDiff_ne_top chartSobolevENorm_const_mul_le chartSobolevENorm_zero
    chartSobolevNormVec_le_of_enorm_sum sum_enorm_eq_ofReal_normVec)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (cnorm_le_sum le_cnorm chart_sum)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open scoped ContDiff ENNReal BigOperators

section CoverBound

/-- Bound `chartSobolevNorm U m 2 f` by the sum of `chartSobolevNorm (B l) m 2 f` over a finite
open cover `U ⊆ ⋃ l ∈ S, B l`. -/
theorem chartSobolevNorm_le_sum_cover {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f)
    {ι : Type*} (S : Finset ι) (B : ι → Set PlaneCoord) (hBo : ∀ l ∈ S, IsOpen (B l))
    (hBsub : ∀ l ∈ S, B l ⊆ U) (hcov : U ⊆ ⋃ l ∈ S, B l) :
    chartSobolevNorm U m 2 f ≤
      ((chartMultiIndices m).card : ℝ) * ∑ l ∈ S, chartSobolevNorm (B l) m 2 f := by
  classical
  obtain ⟨G, hG⟩ := hf
  have hle1 : chartSobolevNorm U m 2 f ≤
      ∑ ab ∈ chartMultiIndices m, (eLpNorm (G ab) 2 (volume.restrict U)).toReal :=
    cnorm_le_sum hU hG
  have hle_ab : ∀ ab ∈ chartMultiIndices m,
      (eLpNorm (G ab) 2 (volume.restrict U)).toReal ≤ ∑ l ∈ S, chartSobolevNorm (B l) m 2 f := by
    intro ab hab
    have hcov_enorm : eLpNorm (G ab) 2 (volume.restrict U) ≤
        ∑ l ∈ S, eLpNorm (G ab) 2 (volume.restrict (B l)) := by
      have hmono : eLpNorm (G ab) 2 (volume.restrict U) ≤
          eLpNorm (G ab) 2 (volume.restrict (⋃ l ∈ S, B l)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hcov le_rfl)
      refine hmono.trans ?_
      have hgen : ∀ T : Finset ι,
          eLpNorm (G ab) 2 (volume.restrict (⋃ l ∈ T, B l)) ≤
            ∑ l ∈ T, eLpNorm (G ab) 2 (volume.restrict (B l)) := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have h1 : eLpNorm (G ab) 2 (volume.restrict (B a ∪ ⋃ l ∈ s, B l)) ≤
              eLpNorm (G ab) 2 (volume.restrict (B a) + volume.restrict (⋃ l ∈ s, B l)) :=
            eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
          have h2 : eLpNorm (G ab) 2 (volume.restrict (B a) + volume.restrict (⋃ l ∈ s, B l)) ≤
              eLpNorm (G ab) 2 (volume.restrict (B a)) +
                eLpNorm (G ab) 2 (volume.restrict (⋃ l ∈ s, B l)) := by
            rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), lintegral_add_measure]
            exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
          exact (h1.trans h2).trans (add_le_add_left ih _)
      exact hgen S
    have hfin : ∀ l ∈ S, eLpNorm (G ab) 2 (volume.restrict (B l)) ≠ ⊤ := fun l hl =>
      ((hG ab hab).2.mono_measure (Measure.restrict_mono (hBsub l hl) le_rfl)).eLpNorm_lt_top.ne
    have htoReal : (eLpNorm (G ab) 2 (volume.restrict U)).toReal ≤
        ∑ l ∈ S, (eLpNorm (G ab) 2 (volume.restrict (B l))).toReal := by
      rw [← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hcov_enorm
    refine htoReal.trans (Finset.sum_le_sum fun l hl => ?_)
    have hGl : HasChartWeakJet (B l) m 2 f G := fun ab' hab' =>
      ⟨chartWeakDerivWord_mono (hBsub l hl) (hG ab' hab').1,
        (hG ab' hab').2.mono_measure (Measure.restrict_mono (hBsub l hl) le_rfl)⟩
    exact (le_cnorm (hBo l hl) ⟨G, hGl⟩ (fun ab' hab' => (hGl ab' hab').1) hab).2
  refine hle1.trans ((Finset.sum_le_sum hle_ab).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Vector-valued version of `chartSobolevNorm_le_sum_cover`. -/
theorem chartSobolevNormVec_le_sum_cover {d : ℕ} {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → Fin d → ℝ} (hf : IsChartSobolevVec U m 2 f)
    {ι : Type*} (S : Finset ι) (B : ι → Set PlaneCoord) (hBo : ∀ l ∈ S, IsOpen (B l))
    (hBsub : ∀ l ∈ S, B l ⊆ U) (hcov : U ⊆ ⋃ l ∈ S, B l) :
    chartSobolevNormVec U m 2 f ≤
      ((chartMultiIndices m).card : ℝ) * ∑ l ∈ S, chartSobolevNormVec (B l) m 2 f := by
  unfold chartSobolevNormVec
  calc ∑ i : Fin d, chartSobolevNorm U m 2 (fun y => f y i)
      ≤ ∑ i : Fin d, ((chartMultiIndices m).card : ℝ) *
          ∑ l ∈ S, chartSobolevNorm (B l) m 2 (fun y => f y i) :=
        Finset.sum_le_sum fun i _ => chartSobolevNorm_le_sum_cover hU (hf i) S B hBo hBsub hcov
    _ = ((chartMultiIndices m).card : ℝ) *
          ∑ l ∈ S, ∑ i : Fin d, chartSobolevNorm (B l) m 2 (fun y => f y i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

end CoverBound

section MulTranslate

/-- Reordering `ℝ × (Fin 2 → ℝ) ≃L[ℝ] ℝ × PlaneCoord` matching `Norms.Mult.local_continuity`. -/
private def paramEquiv : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × PlaneCoord) where
  toFun p := (p.2 0, !₂[p.1, p.2 1])
  invFun q := (q.2 0, ![q.1, q.2 1])
  left_inv p := by
    ext
    · simp
    · rename_i i; fin_cases i <;> simp
  right_inv q := by
    ext
    · simp
    · rename_i i; fin_cases i <;> simp
  map_add' p₁ p₂ := by
    ext
    · simp
    · rename_i i; fin_cases i <;> simp
  map_smul' r p := by
    ext
    · simp
    · rename_i i; fin_cases i <;> simp
  continuous_toFun := ((continuous_apply 0).comp continuous_snd).prod_mk
    (by
      have h : (fun p : ℝ × (Fin 2 → ℝ) => (!₂[p.1, p.2 1] : PlaneCoord)) =
          fun p => p.1 • planeDir 0 + (p.2 1) • planeDir 1 := by
        ext p i; fin_cases i <;> simp [planeDir]
      rw [h]
      exact (continuous_fst.smul continuous_const).add
        (((continuous_apply 1).comp continuous_snd).smul continuous_const))
  continuous_invFun := ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).prod_mk
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd)

private theorem paramEquiv_apply_f (t : ℝ) (y : PlaneCoord) :
    paramEquiv (y 0, ![t, y 1]) = (t, y) := by
  apply Prod.ext
  · change (![t, y 1] : Fin 2 → ℝ) 0 = t; simp
  · ext i; change (!₂[y 0, (![t, y 1] : Fin 2 → ℝ) 1] : PlaneCoord) i = y i
    fin_cases i <;> simp

private theorem chartSobolevNormVec_translate_le {U V : Set PlaneCoord} (_hU : IsOpen U) (_hV : IsOpen V)
    {v : PlaneCoord} (hsub : (fun y => y + v) '' V ⊆ U) {n m : ℕ}
    {F : PlaneCoord → Fin n → ℝ} (hF : IsChartSobolevVec U m 2 F) :
    IsChartSobolevVec V m 2 (fun y => F (y + v)) ∧
    chartSobolevNormVec V m 2 (fun y => F (y + v)) ≤ chartSobolevNormVec U m 2 F := by
  have hcomp : ∀ i : Fin n,
      IsChartSobolev V m 2 (fun y => F (y + v) i) ∧
      chartSobolevENorm V m 2 (fun y => F (y + v) i) ≤ chartSobolevENorm U m 2 (fun y => F y i) := by
    intro i
    have hmp := measurePreserving_add_restrict V v
    obtain ⟨G, hG⟩ := hF i
    have hGV : HasChartWeakJet V m 2 (fun y => F (y + v) i) (fun ab y => G ab (y + v)) := fun ab hab =>
      ⟨HoferGluing.Preglue.chartWeakDerivWord_comp_add_right (U := V) (v := v) _
        (chartWeakDerivWord_mono hsub (hG ab hab).1),
        ((hG ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp⟩
    refine ⟨⟨_, hGV⟩, ?_⟩
    unfold chartSobolevENorm chartSobolevNormPow
    refine ENNReal.rpow_le_rpow (le_iInf fun G' => le_iInf fun hG' => ?_) (by norm_num)
    have hGV' : HasChartWeakJet V m 2 (fun y => F (y + v) i) (fun ab y => G' ab (y + v)) := fun ab hab =>
      ⟨HoferGluing.Preglue.chartWeakDerivWord_comp_add_right (U := V) (v := v) _
        (chartWeakDerivWord_mono hsub (hG' ab hab).1),
        ((hG' ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp⟩
    refine (iInf₂_le (fun ab y => G' ab (y + v)) hGV').trans ?_
    unfold chartJetNormPow
    refine Finset.sum_le_sum fun ab hab => ?_
    have heq_int : ∫⁻ y in V, (‖G' ab (y + v)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ z in (fun y => y + v) '' V, (‖G' ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal :=
      hmp.lintegral_comp_emb (Homeomorph.addRight v).measurableEmbedding
        (fun z => (‖G' ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
    dsimp only
    rw [heq_int]
    exact lintegral_mono_set hsub
  refine ⟨fun i => (hcomp i).1, ?_⟩
  unfold chartSobolevNormVec chartSobolevNorm
  refine Finset.sum_le_sum fun i _ => ?_
  have hfin : chartSobolevENorm U m 2 (fun y => F y i) ≠ ⊤ :=
    HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.chartSobolevENorm_ne_top_of_sobolev (hF i)
  exact ENNReal.toReal_mono hfin (hcomp i).2

/-- Unified patch continuity under smooth linear operator family + continuous axial translation. -/
theorem tendsto_chartSobolevNormVec_mul_translate {n m : ℕ} (hm : 4 ≤ m)
    {B B' B'' : Set PlaneCoord} (hBo : IsOpen B) (hB'o : IsOpen B') (hB''o : IsOpen B'')
    (hBB' : IsChartRelCompact B B') (hB'B'' : IsChartRelCompact B' B'')
    {t₀ : ℝ} {c : ℝ → ℝ} (hc_cont : ContinuousAt c t₀)
    {F : PlaneCoord → Fin n → ℝ}
    (hF : IsChartSobolevVec ((fun y => y - !₂[0, c t₀]) '' B'') m 2 F)
    {A : ℝ → PlaneCoord → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))}
    {O : Set (ℝ × PlaneCoord)} (hOo : IsOpen O)
    (hOsub : ({t₀} : Set ℝ) ×ˢ closure B' ⊆ O)
    (hA_cd : ContDiffOn ℝ ∞ (fun p : ℝ × PlaneCoord => A p.1 p.2) O) :
    (∀ᶠ t in 𝓝 t₀, IsChartSobolevVec B m 2
      (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c t₀])))) ∧
    Tendsto (fun t : ℝ => chartSobolevNormVec B m 2
      (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c t₀])))) (𝓝 t₀) (𝓝 0) := by
  let c₀ : ℝ := c t₀
  let F₀ : PlaneCoord → Fin n → ℝ := fun y => F (y - !₂[0, c₀])
  have hF₀_B'' : IsChartSobolevVec B'' m 2 F₀ := by
    have hU_o : IsOpen ((fun y : PlaneCoord => y - !₂[0, c₀]) '' B'') :=
      (Homeomorph.subRight (!₂[0, c₀])).isOpenMap _ hB''o
    have him : (fun y : PlaneCoord => y + (-!₂[0, c₀])) '' B'' = (fun y => y - !₂[0, c₀]) '' B'' := by
      ext z; simp [sub_eq_add_neg]
    have h1 := (chartSobolevNormVec_translate_le hU_o hB''o (by rw [him]) hF).1
    simpa [F₀, sub_eq_add_neg] using h1
  -- Step 1: fixed smooth multiplier `A t₀` bound on `B ⋐ B'`.
  let M₀ : PlaneCoord → Matrix (Fin n) (Fin n) ℝ := fun y =>
    LinearMap.toMatrix' (A t₀ y).toLinearMap
  have hM₀_open : IsOpen {y : PlaneCoord | (t₀, y) ∈ O} :=
    hOo.preimage (continuous_const.prod_mk continuous_id)
  have hM₀_sub : closure B ⊆ {y : PlaneCoord | (t₀, y) ∈ O} :=
    (closure_mono (subset_closure.trans hBB'.2)).trans (fun y hy => hOsub ⟨rfl, hy⟩)
  have hM₀_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M₀ y i j) {y : PlaneCoord | (t₀, y) ∈ O} := by
    intro r
    have h1 : ContDiffOn ℝ ∞ (fun y : PlaneCoord => A t₀ y) {y | (t₀, y) ∈ O} :=
      hA_cd.comp (contDiffOn_const.prod contDiffOn_id) fun _ hy => hy
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    have heval : (fun y : PlaneCoord => M₀ y i j) =
        fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
          ((A t₀ y) (Pi.single j 1)) := by
      ext y
      simp only [M₀, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.proj_apply]
      have hsing : (fun j' : Fin n => if j' = j then (1 : ℝ) else 0) = Pi.single j 1 := by
        ext j'; simp [Pi.single_apply]
      rw [hsing]
    rw [heval]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))).contDiff.comp_contDiffOn h1).of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := matrixMultiplier (Fin n) {y | (t₀, y) ∈ O} hM₀_open M₀ hM₀_cd
    m 2 ⟨by norm_num, by norm_num⟩ B hBo ⟨hBB'.1, hM₀_sub⟩
  -- Step 2: tube around `{t₀} ×ˢ closure B'` inside `O` for `Norms.Mult.local_continuity`.
  obtain ⟨U_t, _, hUt_o, _, ht₀U, hB'V, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hB'B''.1 hOo hOsub
  obtain ⟨δ_tube, hδ_tube_pos, hδ_tube⟩ := Metric.isOpen_iff.1 hUt_o t₀ (ht₀U rfl)
  let δ₀ : ℝ := δ_tube / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ_tube_pos
  have hK_sub_O : closedBall t₀ δ₀ ×ˢ closure B' ⊆ O := fun z hz => by
    rcases hz with ⟨hz_ball, hz_B'⟩
    have hz1 : z.1 ∈ ball t₀ δ_tube := by
      rw [mem_ball]; rw [mem_closedBall] at hz_ball; dsimp only [δ₀] at hz_ball; linarith
    exact hUV (Set.mk_mem_prod (hδ_tube hz1) (hB'V hz_B'))
  let W_dom : Set (ℝ × (Fin 2 → ℝ)) := paramEquiv ⁻¹' O
  let K_dom : Set (ℝ × (Fin 2 → ℝ)) := paramEquiv ⁻¹' (closedBall t₀ δ₀ ×ˢ closure B')
  have hWo : IsOpen W_dom := hOo.preimage paramEquiv.continuous
  have hKc : IsCompact K_dom := by
    have : K_dom = paramEquiv.symm '' (closedBall t₀ δ₀ ×ˢ closure B') := by
      ext p; constructor
      · intro h; exact ⟨paramEquiv p, h, paramEquiv.symm_apply_apply p⟩
      · rintro ⟨q, hq, rfl⟩; simpa [K_dom] using hq
    rw [this]
    exact ((isCompact_closedBall t₀ δ₀).prod hB'B''.1).image paramEquiv.symm.continuous
  have hKW : K_dom ⊆ W_dom := Set.preimage_mono hK_sub_O
  let Φ : ℝ × (Fin 2 → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun p => A (paramEquiv p).1 (paramEquiv p).2
  have hΦ_cd : ContDiffOn ℝ ∞ Φ W_dom :=
    hA_cd.comp paramEquiv.contDiff.contDiffOn (fun _ hp => hp)
  -- Uniform bound on shifted `F` norm on `B'`.
  let U_src : Set PlaneCoord := (fun y => y - !₂[0, c₀]) '' B''
  have hU_src_open : IsOpen U_src := (Homeomorph.subRight (!₂[0, c₀])).isOpenMap _ hB''o
  have hshift_open : IsOpen {z : ℝ × PlaneCoord | z.2 - !₂[0, z.1] ∈ U_src} :=
    hU_src_open.preimage (continuous_snd.sub (by
      have h : (fun z : ℝ × PlaneCoord => (!₂[0, z.1] : PlaneCoord)) = fun z => z.1 • planeDir 1 := by
        ext z i; fin_cases i <;> simp [planeDir]
      rw [h]; exact continuous_fst.smul continuous_const))
  have hshift_mem : ({c₀} : Set ℝ) ×ˢ closure B' ⊆ {z : ℝ × PlaneCoord | z.2 - !₂[0, z.1] ∈ U_src} := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    rw [Set.mem_singleton_iff] at hr; subst hr
    exact ⟨y, hB'B''.2 hy, rfl⟩
  obtain ⟨V_c, _, hVco, _, hc₀V, hB'Vc, hprod_c⟩ :=
    generalized_tube_lemma isCompact_singleton hB'B''.1 hshift_open hshift_mem
  have hcf_nhds : ∀ᶠ t in 𝓝 t₀, c t ∈ V_c := hc_cont.preimage_mem_nhds (hVco.mem_nhds (hc₀V rfl))
  -- Reference `f₁ y = ![t₀, y 1]` Sobolev norm bound `R_f`.
  let f₁ : PlaneCoord → Fin 2 → ℝ := fun y => ![t₀, y 1]
  have hf₁_fin : ∀ i : Fin 2, chartSobolevENorm B' m 2 (fun y => f₁ y i) ≠ ⊤ := by
    intro i
    fin_cases i
    · exact chartSobolevENorm_of_contDiff_ne_top hB'o hB'B''.1 contDiff_const m
    · exact chartSobolevENorm_of_contDiff_ne_top hB'o hB'B''.1
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff m
  let R_f : ℝ≥0∞ := ∑ i : Fin 2, chartSobolevENorm B' m 2 (fun y => f₁ y i)
  have hR_f : R_f ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (hf₁_fin i).lt_top).ne
  have h1_fin : chartSobolevENorm B' m 2 (fun _ : PlaneCoord => (1 : ℝ)) ≠ ⊤ :=
    chartSobolevENorm_of_contDiff_ne_top hB'o hB'B''.1 contDiff_const m
  set C1 : ℝ := (chartSobolevENorm B' m 2 (fun _ : PlaneCoord => (1 : ℝ))).toReal
  -- Translation continuity of `F₀ (· - !₂[0, c t - c₀]) - F₀` on `B ⋐ B''`.
  have htrans_tend : Tendsto (fun t : ℝ =>
      chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))) (𝓝 t₀) (𝓝 0) := by
    have hshift_zero : Tendsto (fun t : ℝ => (!₂[0, c t - c₀] : PlaneCoord)) (𝓝 t₀) (𝓝 0) := by
      have h : (fun t : ℝ => (!₂[0, c t - c₀] : PlaneCoord)) = fun t => (c t - c₀) • planeDir 1 := by
        ext t i; fin_cases i <;> simp [planeDir]
      rw [h]
      have h0 : Tendsto (fun t : ℝ => c t - c₀) (𝓝 t₀) (𝓝 0) := by simpa [c₀] using hc_cont.sub_const c₀
      simpa using h0.smul_const (planeDir 1)
    have hBB'' : closure B ⊆ B'' :=
      (closure_mono (subset_closure.trans hBB'.2)).trans hB'B''.2
    have hcomp : ∀ i : Fin n, Tendsto (fun t : ℝ =>
        chartSobolevNorm B m 2 (fun y => F (y - !₂[0, c t]) i - F (y - !₂[0, c₀]) i)) (𝓝 t₀) (𝓝 0) := by
      intro i
      have h1 := (tendsto_chartSobolevNorm_translate hB''o hBo hBB'.1 hBB'' (hF₀_B'' i)).comp hshift_zero
      refine h1.congr fun t => ?_
      dsimp only [Function.comp_apply]
      congr 1; ext y
      have heq : y - !₂[0, c t - c₀] - !₂[0, c₀] = y - !₂[0, c t] := by
        ext j; fin_cases j
        · simp
        · simp; ring
      simp only [F₀, heq]
    have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ => hcomp i
    simpa [chartSobolevNormVec] using hsum
  -- Prove ε-δ convergence + Sobolev membership at `t₀`.
  suffices hmain : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀,
      IsChartSobolevVec B m 2 (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c₀]))) ∧
      dist (chartSobolevNormVec B m 2
        (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c₀])))) 0 < ε from
    ⟨(hmain 1 zero_lt_one).mono fun _ h => h.1,
      Metric.tendsto_nhds.2 fun ε hε => (hmain ε hε).mono fun _ h => h.2⟩
  intro ε hε
  have hCF_nn : 0 ≤ chartSobolevNormVec U_src m 2 F :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  let ε₁ : ℝ := ε / (2 * ((chartMultiIndices m).card : ℝ) * (chartSobolevNormVec U_src m 2 F + 1))
  have hcard_pos : (0 : ℝ) < ((chartMultiIndices m).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨(0, 0), by simp [chartMultiIndices]⟩
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨η, hη_pos, hloc⟩ := Norms.Mult.local_continuity 2 n n m hm B' B hB'o hBo hBB'
    W_dom K_dom hWo hKc hKW Φ hΦ_cd R_f hR_f ε₁ hε₁_pos
  let δ_s : ℝ := min δ₀ (η / (C1 + 1))
  have hδ_s_pos : 0 < δ_s := lt_min hδ₀_pos (div_pos hη_pos (by positivity))
  have htr_small : ∀ᶠ t in 𝓝 t₀,
      chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) <
        ε / (2 * ((chartMultiIndices m).card : ℝ) * C_A) := by
    have h0 := Metric.tendsto_nhds.1 htrans_tend (ε / (2 * ((chartMultiIndices m).card : ℝ) * C_A))
      (div_pos hε (by positivity))
    filter_upwards [h0] with t ht
    have hnn : 0 ≤ chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    simpa [Real.dist_eq, abs_of_nonneg hnn] using ht
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_s_pos, hcf_nhds, htr_small] with t ht hct htr
  have ht_abs : |t - t₀| < δ_s := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  -- Term 1: `(A t y - A t₀ y) (F (y - !₂[0, c t]))` via `Norms.Mult.local_continuity`.
  let f_t : PlaneCoord → Fin 2 → ℝ := fun y => ![t, y 1]
  have hf_t_cont : ContinuousOn f_t B' := continuousOn_pi.2 fun i => by
    fin_cases i; exact continuousOn_const; exact (continuous_apply 1).continuousOn
  have hf₁_cont : ContinuousOn f₁ B' := continuousOn_pi.2 fun i => by
    fin_cases i; exact continuousOn_const; exact (continuous_apply 1).continuousOn
  have hf_t_K : ∀ y ∈ B', (y 0, f_t y) ∈ K_dom := fun y hy => by
    change paramEquiv (y 0, ![t, y 1]) ∈ closedBall t₀ δ₀ ×ˢ closure B'
    rw [paramEquiv_apply_f]
    refine ⟨?_, subset_closure hy⟩
    rw [mem_closedBall, Real.dist_eq]
    exact (lt_of_lt_of_le ht_abs (min_le_left _ _)).le
  have hf₁_K : ∀ y ∈ B', (y 0, f₁ y) ∈ K_dom := fun y hy => by
    change paramEquiv (y 0, ![t₀, y 1]) ∈ closedBall t₀ δ₀ ×ˢ closure B'
    rw [paramEquiv_apply_f]
    exact ⟨mem_closedBall_self hδ₀_pos.le, subset_closure hy⟩
  have hdiff_f : (∑ i : Fin 2, chartSobolevENorm B' m 2 (fun y => f_t y i - f₁ y i)) ≤
      ENNReal.ofReal η := by
    rw [Fin.sum_univ_two]
    have h1 : (fun y : PlaneCoord => f_t y 1 - f₁ y 1) = fun _ => (0 : ℝ) := by ext y; simp [f_t, f₁]
    have h0 : (fun y : PlaneCoord => f_t y 0 - f₁ y 0) = fun _ => (t - t₀) * (1 : ℝ) := by ext y; simp [f_t, f₁]
    rw [h1, chartSobolevENorm_zero, add_zero, h0]
    refine (chartSobolevENorm_const_mul_le (t - t₀) (fun _ => 1)).trans ?_
    rw [← ENNReal.ofReal_toReal h1_fin, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htη : |t - t₀| ≤ η / (C1 + 1) := (lt_of_lt_of_le ht_abs (min_le_right _ _)).le
    have hC1_nn : 0 ≤ C1 := ENNReal.toReal_nonneg
    calc |t - t₀| * C1 ≤ (η / (C1 + 1)) * C1 := mul_le_mul_of_nonneg_right htη hC1_nn
      _ ≤ (η / (C1 + 1)) * (C1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_pos hη_pos (by linarith)).le
      _ = η := div_mul_cancel₀ η (by linarith)
  have hsub_B' : (fun y : PlaneCoord => y + (-!₂[0, c t])) '' B' ⊆ U_src := by
    rintro _ ⟨y, hy, rfl⟩
    have := hprod_c (Set.mk_mem_prod hct (hB'Vc (subset_closure hy)))
    simpa [sub_eq_add_neg] using this
  have hFt_B' := chartSobolevNormVec_translate_le hU_src_open hB'o hsub_B' hF
  have hFt_sob : IsChartSobolevVec B' m 2 (fun y => F (y - !₂[0, c t])) := by
    simpa only [sub_eq_add_neg] using hFt_B'.1
  have hFt_norm : chartSobolevNormVec B' m 2 (fun y => F (y - !₂[0, c t])) ≤
      chartSobolevNormVec U_src m 2 F := by
    simpa only [sub_eq_add_neg] using hFt_B'.2
  have hloc_res := hloc f_t f₁ (fun y => F (y - !₂[0, c t])) hf_t_cont hf₁_cont hf_t_K hf₁_K
    le_rfl hdiff_f hFt_sob
  have hpt1 : ∀ y : PlaneCoord,
      (Φ (y 0, f_t y) - Φ (y 0, f₁ y)) (F (y - !₂[0, c t])) =
        (A t y - A t₀ y) (F (y - !₂[0, c t])) := fun y => by
    simp only [Φ, f_t, f₁, ContinuousLinearMap.sub_apply, paramEquiv_apply_f]
  have hterm1_sob : IsChartSobolevVec B m 2 (fun y => (A t y - A t₀ y) (F (y - !₂[0, c t]))) := by
    intro j
    simpa only [hpt1] using hloc_res.1 j
  have hterm1_le : chartSobolevNormVec B m 2 (fun y => (A t y - A t₀ y) (F (y - !₂[0, c t]))) ≤
      ε₁ * chartSobolevNormVec U_src m 2 F := by
    have hnn_g : 0 ≤ chartSobolevNormVec B' m 2 (fun y => F (y - !₂[0, c t])) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hle_b := chartSobolevNormVec_le_of_enorm_sum (mul_nonneg hε₁_pos.le hnn_g) (by
      have h1 := hloc_res.2
      rw [sum_enorm_eq_ofReal_normVec hFt_sob, ← ENNReal.ofReal_mul hε₁_pos.le] at h1
      simpa only [hpt1] using h1)
    exact hle_b.trans (mul_le_mul_of_nonneg_left hFt_norm hε₁_pos.le)
  -- Term 2: `A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))` via `matrixMultiplier`.
  have hdiff_sob : IsChartSobolevVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) := by
    intro j
    have h1 : IsChartSobolev B m 2 (fun y => F (y - !₂[0, c t]) j) :=
      isChartSobolev_mono (subset_closure.trans hBB'.2) (hFt_sob j)
    have h2 : IsChartSobolev B m 2 (fun y => F (y - !₂[0, c₀]) j) :=
      isChartSobolev_mono ((subset_closure.trans hBB'.2).trans (subset_closure.trans hB'B''.2)) (hF₀_B'' j)
    have hsub_fn := chart_sum hBo (Finset.univ : Finset (Fin 2))
      (fun a y => if a = 0 then F (y - !₂[0, c t]) j else -(F (y - !₂[0, c₀]) j))
      (fun a _ => by
        fin_cases a
        · exact h1
        · obtain ⟨G, hG⟩ := h2
          exact ⟨fun ab y => -G ab y, fun ab hab => ⟨chartWeakDerivWord_neg B _ (hG ab hab).1, (hG ab hab).2.neg⟩⟩)
    have heq_f : (fun y => ∑ a : Fin 2, if a = 0 then F (y - !₂[0, c t]) j else -(F (y - !₂[0, c₀]) j)) =
        fun y => F (y - !₂[0, c t]) j - F (y - !₂[0, c₀]) j := by
      ext y; rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]
    simpa only [heq_f] using hsub_fn.1
  have hterm2 := hC_A (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) hdiff_sob
  have hmulVec_eq : ∀ y : PlaneCoord,
      (M₀ y).mulVec (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) =
        A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) := fun y => by
    dsimp only [M₀]
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hterm2_sob : IsChartSobolevVec B m 2 (fun y => A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))) := by
    simpa only [hmulVec_eq] using hterm2.1
  have hterm2_le : chartSobolevNormVec B m 2 (fun y => A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))) ≤
      C_A * chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) := by
    simpa only [hmulVec_eq] using hterm2.2
  -- Combine Term 1 + Term 2 via `chart_sum`.
  have hcomb_sob : IsChartSobolevVec B m 2
      (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c₀]))) := by
    intro j
    have hcs := (chart_sum hBo (Finset.univ : Finset (Fin 2))
      (fun a y => if a = 0 then (A t y - A t₀ y) (F (y - !₂[0, c t])) j
        else A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) j)
      (fun a _ => by fin_cases a; exact hterm1_sob j; exact hterm2_sob j)).1
    have heq_s : (fun y => ∑ a : Fin 2, if a = 0 then (A t y - A t₀ y) (F (y - !₂[0, c t])) j
        else A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) j) =
        fun y => A t y (F (y - !₂[0, c t])) j - A t₀ y (F (y - !₂[0, c₀])) j := by
      ext y; rw [Fin.sum_univ_two]; simp [map_sub]
    simpa only [heq_s] using hcs
  have hcomb_le : chartSobolevNormVec B m 2
      (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c₀]))) ≤
      ((chartMultiIndices m).card : ℝ) *
        (chartSobolevNormVec B m 2 (fun y => (A t y - A t₀ y) (F (y - !₂[0, c t]))) +
          chartSobolevNormVec B m 2 (fun y => A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])))) := by
    unfold chartSobolevNormVec
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs := (chart_sum hBo (Finset.univ : Finset (Fin 2))
      (fun a y => if a = 0 then (A t y - A t₀ y) (F (y - !₂[0, c t])) j
        else A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) j)
      (fun a _ => by fin_cases a; exact hterm1_sob j; exact hterm2_sob j)).2
    have heq_s : (fun y => ∑ a : Fin 2, if a = 0 then (A t y - A t₀ y) (F (y - !₂[0, c t])) j
        else A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) j) =
        fun y => A t y (F (y - !₂[0, c t])) j - A t₀ y (F (y - !₂[0, c₀])) j := by
      ext y; rw [Fin.sum_univ_two]; simp [map_sub]
    rw [heq_s, Fin.sum_univ_two] at hcs
    simpa using hcs
  have hnn_tot : 0 ≤ chartSobolevNormVec B m 2
      (fun y => A t y (F (y - !₂[0, c t])) - A t₀ y (F (y - !₂[0, c₀]))) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨hcomb_sob, ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_tot]
  have h1_lt : ((chartMultiIndices m).card : ℝ) *
      chartSobolevNormVec B m 2 (fun y => (A t y - A t₀ y) (F (y - !₂[0, c t]))) < ε / 2 := by
    have hle := mul_le_mul_of_nonneg_left hterm1_le hcard_pos.le
    refine lt_of_le_of_lt hle ?_
    dsimp only [ε₁]
    have hden_pos : 0 < 2 * ((chartMultiIndices m).card : ℝ) * (chartSobolevNormVec U_src m 2 F + 1) := by
      positivity
    rw [show ((chartMultiIndices m).card : ℝ) * (ε / (2 * ((chartMultiIndices m).card : ℝ) *
        (chartSobolevNormVec U_src m 2 F + 1)) * chartSobolevNormVec U_src m 2 F) =
        (ε / 2) * (chartSobolevNormVec U_src m 2 F / (chartSobolevNormVec U_src m 2 F + 1)) by
      have hcne : ((chartMultiIndices m).card : ℝ) ≠ 0 := hcard_pos.ne'
      have hfne : chartSobolevNormVec U_src m 2 F + 1 ≠ 0 := by linarith
      field_simp [hcne, hfne]; ring]
    have hfrac : chartSobolevNormVec U_src m 2 F / (chartSobolevNormVec U_src m 2 F + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have h2_lt : ((chartMultiIndices m).card : ℝ) *
      chartSobolevNormVec B m 2 (fun y => A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))) < ε / 2 := by
    have hle := mul_le_mul_of_nonneg_left hterm2_le hcard_pos.le
    refine lt_of_le_of_lt hle ?_
    have hmul := mul_lt_mul_of_pos_left htr (mul_pos hcard_pos hC_A_pos)
    have heq : ((chartMultiIndices m).card : ℝ) * C_A *
        (ε / (2 * ((chartMultiIndices m).card : ℝ) * C_A)) = ε / 2 := by
      have hcne : ((chartMultiIndices m).card : ℝ) ≠ 0 := hcard_pos.ne'
      have hAne : C_A ≠ 0 := hC_A_pos.ne'
      field_simp [hcne, hAne]; ring
    linarith [show ((chartMultiIndices m).card : ℝ) * (C_A *
        chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))) =
        ((chartMultiIndices m).card : ℝ) * C_A *
        chartSobolevNormVec B m 2 (fun y => F (y - !₂[0, c t]) - F (y - !₂[0, c₀])) by ring]
  linarith [mul_add ((chartMultiIndices m).card : ℝ)
    (chartSobolevNormVec B m 2 (fun y => (A t y - A t₀ y) (F (y - !₂[0, c t]))))
    (chartSobolevNormVec B m 2 (fun y => A t₀ y (F (y - !₂[0, c t]) - F (y - !₂[0, c₀]))))]

end MulTranslate

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
