import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeOp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Tail
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner

/-!
# Tube Decay, Stabilization Radius, and Cutoff-Shift Bounds (`StabHom.RightInvTubeDecay`)

Provides three reusable analytical ingredients for the right-inverse contraction proof:
1. `exists_stab_radius`: uniform axial support radius `R_s ≥ 0` for any
   `FloerCompactStabilization m`.
2. `smul_smooth_enorm_bound`: quantitative `chartSobolevENorm` bound for multiplying a
   `W^{m,2}` vector function on a bounded open set `U` by a globally smooth scalar function.
3. `exists_halfNeck_v_decay`: uniform `W^{k,2}` smallness on shifted balls `ball !₂[τ, s₀] (r / 2)`
   (`τ ∈ [0, 1]`, `|s₀| ≤ L / 2`, `0 < r ≤ 1 / 4`) of the tube-coordinate maps `v₁, v₂, vL`
   for sufficiently long necks `L ≥ L_dec`.
4. `floerTailNorm_cut_shift_le`: exponential decay `O(exp(-δ * L))` of the half-neck
   cutoff-derivative terms `a (w 1 - L / 2) • g !₂[w 0, 2 * L - w 1]`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   exists_tube_ball exists_end_log_small)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (targetModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex logAt_contOn refl_sob refl_iso coord_dist pt_norm sob_of_jets jets_sq_le enorm_ne_top)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_add enorm_res enorm_add)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
  (sob_shift enorm_shift two_exp2 log_refl)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient
  (log_tail)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Uniform stabilization support radius -/
section StabRadius

/-- Every `FloerCompactStabilization m` has a uniform axial support radius `R_s ≥ 0`:
for all `a : Aux C.n` and any representative `η` of `C.L a`, `η = 0` a.e. on `|z 1| > R_s`. -/
theorem exists_stab_radius {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) :
    ∃ R_s : ℝ, 0 ≤ R_s ∧
      ∀ (a : Aux C.n) (η : FloerForms m.stage.includeData.1.raw),
        m.tgt.rel (C.L a) η →
        ∀ᵐ z ∂volume.restrict {z : PlaneCoord | R_s < |z 1|}, η z = 0 := by
  have hbasis : ∀ i : Fin C.n, ∃ (η : FloerForms m.stage.includeData.1.raw) (R : ℝ),
      m.tgt.rel (C.L (Pi.single i 1)) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := by
    intro i
    obtain ⟨η, hrel, R, hR⟩ := C.away (Pi.single i 1)
    exact ⟨η, R, hrel, hR⟩
  choose η_b R_b hrel_b hR_b using hbasis
  let R_s : ℝ := ∑ i : Fin C.n, max 0 (R_b i)
  have hRs_nn : 0 ≤ R_s := Finset.sum_nonneg fun i _ => le_max_left 0 (R_b i)
  have hRb_le : ∀ i : Fin C.n, R_b i ≤ R_s := fun i =>
    (le_max_right 0 (R_b i)).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (R_b j)) (Finset.mem_univ i))
  refine ⟨R_s, hRs_nn, fun a η hη => ?_⟩
  let η_a : FloerForms m.stage.includeData.1.raw := fun z => ∑ i : Fin C.n, a i • η_b i z
  have hrel_a : m.tgt.rel (C.L a) η_a := by
    have ha_sum : a = ∑ i : Fin C.n, a i • (Pi.single i (1 : ℝ) : Aux C.n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [ha_sum, map_sum]
    have hsum_rel : ∀ s : Finset (Fin C.n),
        m.tgt.rel (∑ i ∈ s, C.L (a i • (Pi.single i (1 : ℝ) : Aux C.n)))
          (fun z => ∑ i ∈ s, a i • η_b i z) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨η₀, hη₀⟩ := m.tgt.isRealization.exists_rep 0
        simpa using m.tgt.isRealization.rel_smul (0 : ℝ) 0 η₀ hη₀
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hstep : m.tgt.rel (C.L (a j • (Pi.single j (1 : ℝ) : Aux C.n)))
            (fun z => a j • η_b j z) := by
          rw [_root_.map_smul]
          exact m.tgt.isRealization.rel_smul (a j) _ _ (hrel_b j)
        have hadd := m.tgt.isRealization.rel_add _ _ _ _ hstep ih
        have hfun : ((fun z => a j • η_b j z) + fun z => ∑ i ∈ s, a i • η_b i z) =
            fun z => ∑ i ∈ insert j s, a i • η_b i z := by
          funext z
          exact (Finset.sum_insert (f := fun i => a i • η_b i z) hj).symm
        rwa [hfun] at hadd
    exact hsum_rel Finset.univ
  have hae : η =ᵐ[volume] η_a := targetModel_rel_ae_eq m.tgt hη hrel_a
  have hae_res : η =ᵐ[volume.restrict {z : PlaneCoord | R_s < |z 1|}] η_a :=
    ae_restrict_of_ae hae
  have hmeas : MeasurableSet {z : PlaneCoord | R_s < |z 1|} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous.abs).measurableSet
  filter_upwards [hae_res, ae_restrict_mem hmeas] with z hz hgt
  rw [hz]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hR_b i z ((hRb_le i).trans hgt.le), smul_zero]

end StabRadius

/-! ### 2. Quantitative smooth scalar multiplier bound -/

section SmoothMult

/-- Quantitative `chartSobolevENorm` bound for multiplying a `W^{m,2}` vector function on a
bounded open set `U` by a globally `C^∞` scalar function `a`. -/
theorem smul_smooth_enorm_bound {n m : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {a : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → Fin n → ℝ,
      (∀ i, IsChartSobolev U m 2 (fun y => f y i)) →
      (∀ i, IsChartSobolev U m 2 (fun y => a y * f y i)) ∧
      (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => a y * f y i)) ≤
        ENNReal.ofReal C * ∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i) := by
  obtain ⟨C, hC_pos, hmult⟩ := matrixMultiplier (Fin n) Set.univ isOpen_univ
    (fun y => a y • (1 : Matrix (Fin n) (Fin n) ℝ))
    (fun r => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
      by_cases hij : i = j
      · subst hij
        simpa using (ha.of_le (by exact_mod_cast le_top)).contDiffOn
      · simp [hij, contDiffOn_const])
    m 2 two_exp2 U hU ⟨hUc, subset_univ _⟩
  refine ⟨C, hC_pos, fun f hf => ?_⟩
  have heq : (fun y => (a y • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (f y)) =
      fun y i => a y * f y i := by
    funext y i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  obtain ⟨hsob, hbd⟩ := hmult f hf
  rw [heq] at hsob hbd
  refine ⟨hsob, ?_⟩
  have hfin_l : ∀ i : Fin n, chartSobolevENorm U m 2 (fun y => a y * f y i) ≠ ⊤ := fun i =>
    enorm_ne_top (hsob i)
  have hfin_r : ∀ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i) ≠ ⊤ := fun i =>
    enorm_ne_top (hf i)
  have hlhs_eq : (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => a y * f y i)) =
      ENNReal.ofReal (chartSobolevNormVec U m 2 (fun y i => a y * f y i)) := by
    unfold chartSobolevNormVec chartSobolevNorm
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin_l i)).symm
  have hrhs_eq : (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i)) =
      ENNReal.ofReal (chartSobolevNormVec U m 2 f) := by
    unfold chartSobolevNormVec chartSobolevNorm
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin_r i)).symm
  rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul hC_pos.le]
  exact ENNReal.ofReal_le_ofReal hbd

end SmoothMult

/-! ### 3. Uniform `W^{k,2}` decay of `v₁, v₂, vL` on shifted half-neck balls -/

section HalfNeckDecay

private theorem isOpen_box (a b c d : ℝ) : IsOpen (Tube.box a b c d) := by
  have c0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))

private theorem isCompact_closure_box (a b c d : ℝ) : IsCompact (closure (Tube.box a b c d)) := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  have hK : IsCompact (e.symm '' (Icc a b ×ˢ Icc c d)) :=
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hK_eq : e.symm '' (Icc a b ×ˢ Icc c d) =
      {y : PlaneCoord | y 0 ∈ Icc a b ∧ y 1 ∈ Icc c d} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h0 : e.symm z 0 = z.1 := congrArg Prod.fst (e.right_inv z)
      have h1 : e.symm z 1 = z.2 := congrArg Prod.snd (e.right_inv z)
      exact ⟨h0.symm ▸ hz.1, h1.symm ▸ hz.2⟩
    · intro hy
      exact ⟨(y 0, y 1), hy, e.left_inv y⟩
  have hK_closed : IsClosed (e.symm '' (Icc a b ×ˢ Icc c d)) := by
    rw [hK_eq]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ?_) hK_closed)
  exact ⟨(y 0, y 1), ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩, e.left_inv y⟩

/-- Local `W^{m,2}` decay of a weighted tail function `f` on any open set `U ⊆ Tube.box (-1) 2 S T`
with `N < S`. -/
private theorem box_enorm_le_exp_tail {n m : ℕ} {δ N S B : ℝ}
    (hδ : 0 ≤ δ) (hNS : N < S) (hSB : S ≤ B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUsub : U ⊆ Tube.box (-1) 2 S B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    (∀ i, IsChartSobolev U m 2 (fun y => f y i)) ∧
    (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i)) ≤
      ENNReal.ofReal (Real.exp (-(δ * S))) *
        ((n : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
  obtain ⟨G, hG, hGfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf
  have hU_strip : U ⊆ endStrip N := fun y hy => by
    show N < y 1; exact lt_trans hNS (hUsub hy).2.1
  have hU_band : Tube.band S B ⊆ endPeriod N := fun y hy =>
    ⟨hy.1, hy.2.1, hNS.le.trans hy.2.2.1⟩
  have hQ_eq : floerTailJetPow m δ N G = ENNReal.ofReal (floerTailNorm m δ N f) ^ 2 := by
    rw [Seminorm.floerTailNorm_eq hG, ENNReal.ofReal_toReal hGfin.ne,
      Seminorm.floerTailJetPow_eq hG]
  have hQ_fin : floerTailJetPow m δ N G < ⊤ := by
    rw [hQ_eq]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top 2
  have hband_fin : ∀ i ab, ab ∈ chartMultiIndices m →
      ∫⁻ y in Tube.band S B, Tube.wsq δ (G i ab) y < ⊤ := by
    intro i ab hab
    refine lt_of_le_of_lt ((lintegral_mono_set hU_band).trans ?_) hQ_fin
    refine (Finset.single_le_sum (f := fun ab' => ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab') y)
      (fun _ _ => zero_le _) hab).trans ?_
    exact Finset.single_le_sum (f := fun j => ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod N, Tube.wsq δ (G j ab') y) (fun _ _ => zero_le _) (Finset.mem_univ i)
  have h_each : ∀ i : Fin n, IsChartSobolev U m 2 (fun y => f y i) ∧
      chartSobolevENorm U m 2 (fun y => f y i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * S))) *
          (3 * ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab) y) := by
    intro i
    have h1 := sob_of_jets (U := U) (m := m) (f := fun y => f y i) (G := G i)
      (B := fun ab => ENNReal.ofReal (Real.exp (-(2 * δ * S))) *
        (3 * ∫⁻ y in Tube.band S B, Tube.wsq δ (G i ab) y))
      (fun ab hab => Tube.word_restrict hU (Seminorm.isOpen_endStrip' N) hU_strip _ _ _ (hG i ab hab).1)
      (fun ab hab => (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_strip le_rfl))
      (fun ab hab =>
        (Tube.sq_le_wsq hδ hU.measurableSet (fun y hy => (hUsub hy).2.1.le) (G i ab)).trans
          (mul_le_mul_left'
            ((lintegral_mono_set hUsub).trans (Tube.box_le_band (hG i ab hab).2.1 _ _)) _))
      (fun ab hab => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) (hband_fin i ab hab)))
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_left' (mul_le_mul_left'
      (Finset.sum_le_sum fun ab _ => lintegral_mono_set hU_band) _) _
  refine ⟨fun i => (h_each i).1, ?_⟩
  have hsq_le : ∀ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i) ≤
      ENNReal.ofReal (Real.exp (-(δ * S))) *
        ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
    intro i
    have h2 : chartSobolevENorm U m 2 (fun y => f y i) ^ 2 ≤
        (ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) ^ 2 := by
      have hterm : ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod N, Tube.wsq δ (G i ab) y ≤
          floerTailJetPow m δ N G :=
        Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, Tube.wsq δ (G j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
      refine (h_each i).2.trans ?_
      refine (mul_le_mul_left' (mul_le_mul_left' hterm _) _).trans ?_
      rw [hQ_eq, mul_pow, mul_pow]
      have hexp : ENNReal.ofReal (Real.exp (-(2 * δ * S))) =
          ENNReal.ofReal (Real.exp (-(δ * S))) ^ 2 := by
        rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      have h3 : ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [hexp, h3]
    have h2' : chartSobolevENorm U m 2 (fun y => f y i) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) ^ (2 : ℝ) := by
      simpa only [ENNReal.rpow_two] using h2
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 h2'
  calc
    (∑ i : Fin n, chartSobolevENorm U m 2 (fun y => f y i))
        ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.exp (-(δ * S))) *
            ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) :=
          Finset.sum_le_sum fun i _ => hsq_le i
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(δ * S))) *
            ((3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (Real.exp (-(δ * S))) *
          ((n : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm m δ N f)) := by
          ring

/-- Uniform `W^{k,2}` smallness on shifted half-neck balls `ball !₂[τ, s₀] (r / 2)`
(`τ ∈ [0, 1]`, `|s₀| ≤ L / 2`, `0 < r ≤ 1 / 4`) of the tube-coordinate maps
`v₁`, `v₂`, and `vL`. -/
theorem exists_halfNeck_v_decay {T : FloerTarget} {p q r_end : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r_end k δ)
    (A : FloerTube q) {η : ℝ} (hη : 0 < η) :
    ∃ L_dec : ℝ, 10 ≤ L_dec ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_dec ≤ L →
        let v₁ : PlaneCoord → Fin A.n → ℝ :=
          fun y => A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))
        let v₂ : PlaneCoord → Fin A.n → ℝ :=
          fun y => A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))
        let vL : PlaneCoord → Fin A.n → ℝ :=
          fun y => A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1))
        ∀ (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
        ∀ (s₀ : ℝ), |s₀| ≤ L / 2 →
        ∀ (rad : ℝ), 0 < rad → rad ≤ 1 / 4 →
          (∀ y ∈ ball !₂[τ, s₀] (rad / 2),
            m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) = Ex A (y 0) (v₁ y) ∧
            m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) = Ex A (y 0) (v₂ y) ∧
            d.glued.stage.map.u ((y 0 : FloerTime), y 1) = Ex A (y 0) (vL y)) ∧
          ContinuousOn v₁ (ball !₂[τ, s₀] (rad / 2)) ∧
          ContinuousOn v₂ (ball !₂[τ, s₀] (rad / 2)) ∧
          ContinuousOn vL (ball !₂[τ, s₀] (rad / 2)) ∧
          (∀ i, IsChartSobolev (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => v₁ y i)) ∧
          (∀ i, IsChartSobolev (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => v₂ y i)) ∧
          (∀ i, IsChartSobolev (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => vL y i)) ∧
          (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => v₁ y i)) ≤ ENNReal.ofReal η ∧
          (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => v₂ y i)) ≤ ENNReal.ofReal η ∧
          (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (rad / 2)) k 2 (fun y => vL y i)) ≤ ENNReal.ofReal η := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_ball A
  obtain ⟨N₁_raw, -, hN₁_raw⟩ := exists_end_log_small m₁.stage.map false A hρ_pos
  obtain ⟨N₂_raw, -, hN₂_raw⟩ := exists_end_log_small m₂.stage.map true A hρ_pos
  let N₁ : ℝ := max 0 N₁_raw
  let N₂ : ℝ := max 0 N₂_raw
  have hin₁ : m₁.stage.map.inTube false A N₁ := fun y hy =>
    (hN₁_raw (y 0 : FloerTime) (y 1) ((le_max_right 0 N₁_raw).trans hy)).1
  have hin₂ : m₂.stage.map.inTube true A N₂ := fun y hy =>
    (hN₂_raw (y 0 : FloerTime) (y 1) ((le_max_right 0 N₂_raw).trans hy)).1
  have htail₁ : IsFloerTail k δ N₁ (m₁.stage.map.logAt false A) :=
    log_tail m₁.stage.includeData.1 false A hin₁ le_rfl
  have htail₂ : IsFloerTail k δ N₂ (m₂.stage.map.logAt true A) :=
    log_tail m₂.stage.includeData.1 true A hin₂ le_rfl
  -- Multiplier constants on the fixed middle box `U_mid = Tube.box (-1) 2 (-3) 3`
  let U_mid : Set PlaneCoord := Tube.box (-1) 2 (-3) 3
  obtain ⟨C_st1, hCst1_pos, hst1⟩ := smul_smooth_enorm_bound (n := A.n) (m := k)
    (isOpen_box (-1) 2 (-3) 3) (isCompact_closure_box (-1) 2 (-3) 3)
    (a := fun y => floerStep (y 1))
    (contDiff_floerStep.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
  obtain ⟨C_st2, hCst2_pos, hst2⟩ := smul_smooth_enorm_bound (n := A.n) (m := k)
    (isOpen_box (-1) 2 (-3) 3) (isCompact_closure_box (-1) 2 (-3) 3)
    (a := fun y => 1 - floerStep (y 1))
    (contDiff_const.sub (contDiff_floerStep.comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff))
  let C_st : ℝ := max 1 (max C_st1 C_st2)
  have hCst_pos : 0 < C_st := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_tail : ℝ :=
    ((A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) *
      (floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) +
       floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) + 1)
  let M_fac : ℝ := 2 * C_st * (K_tail + 1) * Real.exp (4 * δ)
  have hM_pos : 0 < M_fac := by
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hn1 : 0 ≤ floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) := ENNReal.toReal_nonneg
    have hn2 : 0 ≤ floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) := ENNReal.toReal_nonneg
    have hK_nn : 0 ≤ K_tail := by positivity
    positivity
  -- Pick `L_dec` large enough that `M_fac * exp(-(δ / 2) * L_dec) ≤ η` and `L_dec ≥ max 10 (2 * (max N₁ N₂ + 5))`
  let L_exp : ℝ := (2 / δ) * Real.log (M_fac / η + 1)
  let L_dec : ℝ := max (max 10 (2 * (max N₁ N₂ + 5))) L_exp
  refine ⟨L_dec, (le_max_left 10 _).trans (le_max_left _ _), fun L d hd hL => ?_⟩
  have hL10 : 10 ≤ L := ((le_max_left 10 _).trans (le_max_left _ _)).trans hL
  have hLN : 2 * (max N₁ N₂ + 5) ≤ L := ((le_max_right 10 _).trans (le_max_left _ _)).trans hL
  have hL_exp : L_exp ≤ L := (le_max_right _ _).trans hL
  have hN1_le : N₁ + 5 ≤ L / 2 := by linarith [le_max_left N₁ N₂]
  have hN2_le : N₂ + 5 ≤ L / 2 := by linarith [le_max_right N₁ N₂]
  have hexp_small : M_fac * Real.exp (-(δ / 2) * L) ≤ η := by
    have harg : Real.log (M_fac / η + 1) ≤ (δ / 2) * L := by
      have h1 : (2 / δ) * Real.log (M_fac / η + 1) ≤ L := hL_exp
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / 2)
      have h3 : (δ / 2) * ((2 / δ) * Real.log (M_fac / η + 1)) = Real.log (M_fac / η + 1) := by
        field_simp [hδ.ne']; ring
      linarith
    have h4 : M_fac / η + 1 ≤ Real.exp ((δ / 2) * L) := by
      rw [← Real.exp_log (by positivity : 0 < M_fac / η + 1)]
      exact Real.exp_le_exp.2 harg
    have h5 : M_fac / η ≤ Real.exp ((δ / 2) * L) := by linarith
    have h6 : M_fac ≤ Real.exp ((δ / 2) * L) * η := (div_le_iff₀ hη).1 h5
    have h7 : M_fac * Real.exp (-(δ / 2) * L) ≤
        (Real.exp ((δ / 2) * L) * η) * Real.exp (-(δ / 2) * L) :=
      mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    have h8 : Real.exp ((δ / 2) * L) * Real.exp (-(δ / 2) * L) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show (Real.exp ((δ / 2) * L) * η) * Real.exp (-(δ / 2) * L) = η by
      calc (Real.exp ((δ / 2) * L) * η) * Real.exp (-(δ / 2) * L)
          = η * (Real.exp ((δ / 2) * L) * Real.exp (-(δ / 2) * L)) := by ring
        _ = η := by rw [h8, mul_one]]
  intro v₁ v₂ vL τ hτ s₀ hs₀ rad hrad hrad4
  have hrad8 : rad / 2 ≤ 1 / 8 := by linarith
  -- Basic coordinate bounds on `ball !₂[τ, s₀] (rad / 2)`
  have hball_coord : ∀ y ∈ ball !₂[τ, s₀] (rad / 2),
      y 0 ∈ Ioo (-1 : ℝ) 2 ∧ |y 1 - s₀| < rad / 2 ∧ |y 1| ≤ L / 2 + 1 := by
    intro y hy
    have h0 := (coord_dist y !₂[τ, s₀] 0).trans_lt (mem_ball.1 hy)
    have h1 := (coord_dist y !₂[τ, s₀] 1).trans_lt (mem_ball.1 hy)
    have h00 : (!₂[τ, s₀] : PlaneCoord) 0 = τ := rfl
    have h11 : (!₂[τ, s₀] : PlaneCoord) 1 = s₀ := rfl
    rw [h00] at h0; rw [h11] at h1
    rw [abs_lt] at h0
    have habs : |y 1| ≤ L / 2 + 1 := by
      rw [abs_le]; rw [abs_lt] at h1; rw [abs_le] at hs₀
      constructor <;> linarith [h1.1, h1.2, hs₀.1, hs₀.2]
    exact ⟨⟨by linarith [h0.1, hτ.1], by linarith [h0.2, hτ.2]⟩, h1, habs⟩
  -- Tube membership and norm `≤ ρ / 2` on `|y 1| ≤ L / 2 + 4`
  have hu1_in : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 4 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧ ‖v₁ y‖ ≤ ρ / 2 := by
    intro y hy
    have hr : N₁_raw ≤ L - y 1 := by linarith [(abs_le.1 hy).2, le_max_right 0 N₁_raw]
    have h := hN₁_raw (y 0 : FloerTime) (L - y 1) hr
    have heq : -(L - y 1) = y 1 - L := by ring
    simpa only [v₁, Bool.false_eq_true, ↓reduceIte, heq] using h
  have hu2_in : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 4 →
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧ ‖v₂ y‖ ≤ ρ / 2 := by
    intro y hy
    have hr : N₂_raw ≤ y 1 + L := by linarith [(abs_le.1 hy).1, le_max_right 0 N₂_raw]
    simpa only [v₂, ↓reduceIte] using hN₂_raw (y 0 : FloerTime) (y 1 + L) hr
  have hvL_formula : ∀ y : PlaneCoord, |y 1| ≤ L / 2 + 4 →
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
      vL y = floerStep (y 1) • v₁ y + (1 - floerStep (y 1)) • v₂ y := by
    intro y hy
    by_cases h1 : 1 ≤ y 1
    · rw [hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h1]
      refine ⟨(hu1_in y hy).1, ?_⟩
      simp only [vL, v₁, hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h1,
        floerStep_one_of_one_le h1, sub_self, one_smul, zero_smul, add_zero]
    · by_cases h2 : y 1 ≤ -1
      · rw [hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h2]
        refine ⟨(hu2_in y hy).1, ?_⟩
        simp only [vL, v₂, hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) h2,
          floerStep_zero_of_le_neg_one h2, sub_zero, zero_smul, one_smul, zero_add]
      · have habs : |y 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have hmid := (hd.2.2.2.2.2.2.2 (y 0 : FloerTime) (y 1) habs).2.2
        let w : Fin A.n → ℝ := floerStep (y 1) • v₁ y + (1 - floerStep (y 1)) • v₂ y
        have ha0 : 0 ≤ floerStep (y 1) := floerStep_nonneg (y 1)
        have ha1 : floerStep (y 1) ≤ 1 := floerStep_le_one (y 1)
        have hw_norm : ‖w‖ ≤ ρ / 2 := by
          calc
            ‖w‖ ≤ ‖floerStep (y 1) • v₁ y‖ + ‖(1 - floerStep (y 1)) • v₂ y‖ := norm_add_le _ _
            _ = floerStep (y 1) * ‖v₁ y‖ + (1 - floerStep (y 1)) * ‖v₂ y‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0,
                    Real.norm_of_nonneg (by linarith)]
            _ ≤ floerStep (y 1) * (ρ / 2) + (1 - floerStep (y 1)) * (ρ / 2) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hu1_in y hy).2 ha0)
                    (mul_le_mul_of_nonneg_left (hu2_in y hy).2 (by linarith))
            _ = ρ / 2 := by ring
        have hw_dom : w ∈ A.dom (y 0 : FloerTime) := hρ_dom _ w (by linarith)
        have hle := A.log_exp (y 0 : FloerTime) w hw_dom
        refine ⟨?_, ?_⟩
        · rw [hmid]; exact hle.1
        · change A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1)) = w
          rw [hmid]; exact hle.2
  -- Helper: `v₁` and `v₂` in terms of `logAt`
  have hv1_eq : ∀ y : PlaneCoord,
      v₁ y = m₁.stage.map.logAt false A (reflectAt false (y + !₂[0, -L])) := by
    intro y
    rw [log_refl]
    change A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) =
      A.log ((y + !₂[0, -L]) 0 : FloerTime)
        (m₁.stage.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1))
    have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
    have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp [sub_eq_add_neg]
    rw [h0, h1]
  have hv2_eq : ∀ y : PlaneCoord,
      v₂ y = m₂.stage.map.logAt true A (y + !₂[0, L]) := by
    intro y
    change A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L)) =
      A.log ((y + !₂[0, L]) 0 : FloerTime)
        (m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1))
    have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
    have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
    rw [h0, h1]
  -- Continuity of `v₁, v₂, vL` on any open set `U` where `|y 1| ≤ L / 2 + 4`
  have hcont_on : ∀ (U : Set PlaneCoord), (∀ y ∈ U, |y 1| ≤ L / 2 + 4) →
      ContinuousOn v₁ U ∧ ContinuousOn v₂ U ∧ ContinuousOn vL U := by
    intro U hU
    have hc1 : ContinuousOn v₁ U := by
      have hmap : Continuous (fun y : PlaneCoord => reflectAt false (y + !₂[0, -L])) := by
        obtain ⟨E, hE⟩ := refl_iso false
        have heq : (fun y : PlaneCoord => reflectAt false (y + !₂[0, -L])) =
            fun y => E (y + !₂[0, -L]) := funext fun y => hE _
        rw [heq]; exact E.continuous.comp (continuous_id.add continuous_const)
      have h1 : ContinuousOn (fun y => m₁.stage.map.logAt false A (reflectAt false (y + !₂[0, -L]))) U :=
        (logAt_contOn m₁.stage.map false A (S := (fun y => reflectAt false (y + !₂[0, -L])) '' U)
          (by
            rintro _ ⟨y, hy, rfl⟩
            change m₁.stage.map.u (((reflectAt false (y + !₂[0, -L])) 0 : FloerTime),
              -((reflectAt false (y + !₂[0, -L])) 1)) ∈
                A.image ((reflectAt false (y + !₂[0, -L])) 0 : FloerTime)
            have h0 : (reflectAt false (y + !₂[0, -L])) 0 = y 0 := by simp [reflectAt, planeDir]
            have h1 : -((reflectAt false (y + !₂[0, -L])) 1) = y 1 - L := by
              simp [reflectAt, planeDir]; ring
            rw [h0, h1]; exact (hu1_in y (hU y hy)).1)).comp hmap.continuousOn (mapsTo_image _ _)
      exact h1.congr fun y _ => hv1_eq y
    have hc2 : ContinuousOn v₂ U := by
      have hmap : Continuous (fun y : PlaneCoord => y + !₂[0, L]) :=
        continuous_id.add continuous_const
      have h2 : ContinuousOn (fun y => m₂.stage.map.logAt true A (y + !₂[0, L])) U :=
        (logAt_contOn m₂.stage.map true A (S := (fun y => y + !₂[0, L]) '' U)
          (by
            rintro _ ⟨y, hy, rfl⟩
            change m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) ∈
              A.image ((y + !₂[0, L]) 0 : FloerTime)
            have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
            have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
            rw [h0, h1]; exact (hu2_in y (hU y hy)).1)).comp hmap.continuousOn (mapsTo_image _ _)
      exact h2.congr fun y _ => hv2_eq y
    have hcL : ContinuousOn vL U := by
      have hst : ContinuousOn (fun y : PlaneCoord => floerStep (y 1)) U :=
        (contDiff_floerStep.continuous.comp (EuclideanSpace.proj (1 : Fin 2)).continuous).continuousOn
      exact ((hst.smul hc1).add ((continuousOn_const.sub hst).smul hc2)).congr
        fun y hy => (hvL_formula y (hU y hy)).2
    exact ⟨hc1, hc2, hcL⟩
  -- Helper: `W^{k,2}` bound for `v₁` and `v₂` on any open set `U ⊆ Tube.box (-1) 2 (-(L / 2 + 4)) (L / 2 + 4)`
  have hv12_box_bd : ∀ (U : Set PlaneCoord), IsOpen U →
      U ⊆ Tube.box (-1) 2 (-(L / 2 + 4)) (L / 2 + 4) →
      (∀ i, IsChartSobolev U k 2 (fun y => v₁ y i)) ∧
      (∀ i, IsChartSobolev U k 2 (fun y => v₂ y i)) ∧
      (∑ i, chartSobolevENorm U k 2 (fun y => v₁ y i)) ≤
        ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) ∧
      (∑ i, chartSobolevENorm U k 2 (fun y => v₂ y i)) ≤
        ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) := by
    intro U hU hUsub
    -- For `v₁`: map `U` by `y ↦ reflectAt false (y + !₂[0, -L])` into `Tube.box (-1) 2 (L / 2 - 4) (3 * L / 2 + 4)`
    let U₁_sh : Set PlaneCoord := (fun y : PlaneCoord => y + !₂[0, -L]) '' U
    let U₁_rf : Set PlaneCoord := reflectAt false '' U₁_sh
    have hU₁_sh_open : IsOpen U₁_sh := (Homeomorph.addRight !₂[0, -L]).isOpenMap U hU
    have hU₁_rf_open : IsOpen U₁_rf := by
      obtain ⟨E, hE⟩ := refl_iso false
      have heq : U₁_rf = E '' U₁_sh := by ext x; simp [U₁_rf, hE]
      rw [heq]; exact E.toHomeomorph.isOpenMap U₁_sh hU₁_sh_open
    have hU₁_rf_sub : U₁_rf ⊆ Tube.box (-1) 2 (L / 2 - 4) (3 * L / 2 + 4) := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have h0 : (reflectAt false (y + !₂[0, -L])) 0 = y 0 := by simp [reflectAt, planeDir]
      have h1 : (reflectAt false (y + !₂[0, -L])) 1 = L - y 1 := by
        simp [reflectAt, planeDir]; ring
      have hyb := hUsub hy
      exact ⟨⟨by rw [h0]; exact hyb.1.1, by rw [h0]; exact hyb.1.2⟩,
        ⟨by rw [h1]; linarith [hyb.2.2], by rw [h1]; linarith [hyb.2.1]⟩⟩
    obtain ⟨h1_sob_rf, h1_bd_rf⟩ := box_enorm_le_exp_tail hδ.le (by linarith) (by linarith)
      hU₁_rf_open hU₁_rf_sub htail₁
    have hv1_sob : ∀ i, IsChartSobolev U k 2 (fun y => v₁ y i) ∧
        chartSobolevENorm U k 2 (fun y => v₁ y i) ≤
          chartSobolevENorm U₁_rf k 2 (fun z => m₁.stage.map.logAt false A z i) := by
      intro i
      have hrf := refl_sob false hU₁_rf_open hU₁_sh_open
        (fun x hx => Set.mem_image_of_mem _ hx) (h1_sob_rf i)
      have hpre : (fun y : PlaneCoord => y + !₂[0, -L]) ⁻¹' U₁_sh = U :=
        Set.preimage_image_eq U (add_left_injective !₂[0, -L])
      have hsh_sob := sob_shift hU₁_sh_open !₂[0, -L] hrf.1
      have hsh_en := enorm_shift hU₁_sh_open !₂[0, -L] k
        (fun x => m₁.stage.map.logAt false A (reflectAt false x) i)
      rw [hpre] at hsh_sob hsh_en
      have hfun : (fun y => v₁ y i) =
          fun y => m₁.stage.map.logAt false A (reflectAt false (y + !₂[0, -L])) i :=
        funext fun y => congrFun (hv1_eq y) i
      rw [hfun]
      exact ⟨hsh_sob, hsh_en.trans hrf.2⟩
    -- For `v₂`: map `U` by `y ↦ y + !₂[0, L]` into `Tube.box (-1) 2 (L / 2 - 4) (3 * L / 2 + 4)`
    let U₂_sh : Set PlaneCoord := (fun y : PlaneCoord => y + !₂[0, L]) '' U
    have hU₂_sh_open : IsOpen U₂_sh := (Homeomorph.addRight !₂[0, L]).isOpenMap U hU
    have hU₂_sh_sub : U₂_sh ⊆ Tube.box (-1) 2 (L / 2 - 4) (3 * L / 2 + 4) := by
      rintro _ ⟨y, hy, rfl⟩
      have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
      have hyb := hUsub hy
      exact ⟨⟨by dsimp only; rw [h0]; exact hyb.1.1, by dsimp only; rw [h0]; exact hyb.1.2⟩,
        ⟨by dsimp only; rw [h1]; linarith [hyb.2.1], by dsimp only; rw [h1]; linarith [hyb.2.2]⟩⟩
    obtain ⟨h2_sob_sh, h2_bd_sh⟩ := box_enorm_le_exp_tail hδ.le (by linarith) (by linarith)
      hU₂_sh_open hU₂_sh_sub htail₂
    have hv2_sob : ∀ i, IsChartSobolev U k 2 (fun y => v₂ y i) ∧
        chartSobolevENorm U k 2 (fun y => v₂ y i) ≤
          chartSobolevENorm U₂_sh k 2 (fun z => m₂.stage.map.logAt true A z i) := by
      intro i
      have hpre : (fun y : PlaneCoord => y + !₂[0, L]) ⁻¹' U₂_sh = U :=
        Set.preimage_image_eq U (add_left_injective !₂[0, L])
      have hsh_sob := sob_shift hU₂_sh_open !₂[0, L] (h2_sob_sh i)
      have hsh_en := enorm_shift hU₂_sh_open !₂[0, L] k
        (fun x => m₂.stage.map.logAt true A x i)
      rw [hpre] at hsh_sob hsh_en
      have hfun : (fun y => v₂ y i) = fun y => m₂.stage.map.logAt true A (y + !₂[0, L]) i :=
        funext fun y => congrFun (hv2_eq y) i
      rw [hfun]
      exact ⟨hsh_sob, hsh_en⟩
    -- Common upper bound conversion
    have h3_eq : (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
    have hexp_eq : Real.exp (-(δ * (L / 2 - 4))) = Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbd1 : (∑ i, chartSobolevENorm U k 2 (fun y => v₁ y i)) ≤
        ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) := by
      refine (Finset.sum_le_sum fun i _ => (hv1_sob i).2).trans (h1_bd_rf.trans ?_)
      rw [h3_eq, show (A.n : ℝ≥0∞) = ENNReal.ofReal (A.n : ℝ) from (ENNReal.ofReal_natCast A.n).symm,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn1 : 0 ≤ floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) := ENNReal.toReal_nonneg
      have hle_K : (A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) *
          floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) ≤ K_tail + 1 := by
        dsimp only [K_tail]
        have h3nn : 0 ≤ (A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
        nlinarith
      have hre : Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) *
          ((A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) *
            floerTailNorm k δ N₁ (m₁.stage.map.logAt false A)) ≤
          Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) * (K_tail + 1) :=
        mul_le_mul_of_nonneg_left hle_K (by positivity)
      linarith [show Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) * (K_tail + 1) =
        Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ)) by ring]
    have hbd2 : (∑ i, chartSobolevENorm U k 2 (fun y => v₂ y i)) ≤
        ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) := by
      refine (Finset.sum_le_sum fun i _ => (hv2_sob i).2).trans (h2_bd_sh.trans ?_)
      rw [h3_eq, show (A.n : ℝ≥0∞) = ENNReal.ofReal (A.n : ℝ) from (ENNReal.ofReal_natCast A.n).symm,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn1 : 0 ≤ floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) := ENNReal.toReal_nonneg
      have hle_K : (A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) *
          floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) ≤ K_tail + 1 := by
        dsimp only [K_tail]
        have h3nn : 0 ≤ (A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
        nlinarith
      have hre : Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) *
          ((A.n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) *
            floerTailNorm k δ N₂ (m₂.stage.map.logAt true A)) ≤
          Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) * (K_tail + 1) :=
        mul_le_mul_of_nonneg_left hle_K (by positivity)
      linarith [show Real.exp (-(δ / 2) * L) * Real.exp (4 * δ) * (K_tail + 1) =
        Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ)) by ring]
    exact ⟨fun i => (hv1_sob i).1, fun i => (hv2_sob i).1, hbd1, hbd2⟩
  -- Apply to `B = ball !₂[τ, s₀] (rad / 2)`
  let B : Set PlaneCoord := ball !₂[τ, s₀] (rad / 2)
  have hB_sub : B ⊆ Tube.box (-1) 2 (-(L / 2 + 4)) (L / 2 + 4) := fun y hy => by
    have hc := hball_coord y hy
    exact ⟨hc.1, ⟨by linarith [(abs_le.1 hc.2.2).1], by linarith [(abs_le.1 hc.2.2).2]⟩⟩
  obtain ⟨hc1, hc2, hcL⟩ := hcont_on B fun y hy => by linarith [(hball_coord y hy).2.2]
  obtain ⟨hsob1, hsob2, hbd1, hbd2⟩ := hv12_box_bd B isOpen_ball hB_sub
  have hK_nn : 0 ≤ K_tail := by
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hn1 : 0 ≤ floerTailNorm k δ N₁ (m₁.stage.map.logAt false A) := ENNReal.toReal_nonneg
    have hn2 : 0 ≤ floerTailNorm k δ N₂ (m₂.stage.map.logAt true A) := ENNReal.toReal_nonneg
    positivity
  have hbase_le : Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ)) ≤ η := by
    have h1 : (K_tail + 1) * Real.exp (4 * δ) ≤ M_fac := by
      dsimp only [M_fac]
      have hC1 : 1 ≤ C_st := le_max_left _ _
      have hpos : 0 ≤ (K_tail + 1) * Real.exp (4 * δ) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (by linarith [show Real.exp (-(δ / 2) * L) * M_fac = M_fac * Real.exp (-(δ / 2) * L) by ring])
  have hbd1' : (∑ i, chartSobolevENorm B k 2 (fun y => v₁ y i)) ≤ ENNReal.ofReal η :=
    hbd1.trans (ENNReal.ofReal_le_ofReal hbase_le)
  have hbd2' : (∑ i, chartSobolevENorm B k 2 (fun y => v₂ y i)) ≤ ENNReal.ofReal η :=
    hbd2.trans (ENNReal.ofReal_le_ofReal hbase_le)
  -- `vL` Sobolev & bound on `B` by 3 cases on `s₀`
  have hvL_sob_bd : (∀ i, IsChartSobolev B k 2 (fun y => vL y i)) ∧
      (∑ i, chartSobolevENorm B k 2 (fun y => vL y i)) ≤ ENNReal.ofReal η := by
    by_cases hhi : 2 ≤ s₀
    · have hae : ∀ i, (fun y => vL y i) =ᵐ[volume.restrict B] (fun y => v₁ y i) := fun i => by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hc := hball_coord y hy
        have hy1 : 1 ≤ y 1 := by linarith [(abs_lt.1 hc.2.1).1]
        have hf := (hvL_formula y (by linarith [hc.2.2])).2
        rw [floerStep_one_of_one_le hy1, sub_self, one_smul, zero_smul, add_zero] at hf
        exact congrFun hf i
      refine ⟨fun i => ?_, ?_⟩
      · obtain ⟨G, hG⟩ := hsob1 i
        exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae i).symm _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
      · have heq : ∀ i, chartSobolevENorm B k 2 (fun y => vL y i) =
            chartSobolevENorm B k 2 (fun y => v₁ y i) := fun i =>
          FloerEndMap.Topo.enorm_congr (hae i)
        simp_rw [heq]; exact hbd1'
    · by_cases hlo : s₀ ≤ -2
      · have hae : ∀ i, (fun y => vL y i) =ᵐ[volume.restrict B] (fun y => v₂ y i) := fun i => by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hc := hball_coord y hy
          have hy1 : y 1 ≤ -1 := by linarith [(abs_lt.1 hc.2.1).2]
          have hf := (hvL_formula y (by linarith [hc.2.2])).2
          rw [floerStep_zero_of_le_neg_one hy1, sub_zero, zero_smul, one_smul, zero_add] at hf
          exact congrFun hf i
        refine ⟨fun i => ?_, ?_⟩
        · obtain ⟨G, hG⟩ := hsob2 i
          exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae i).symm _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
        · have heq : ∀ i, chartSobolevENorm B k 2 (fun y => vL y i) =
              chartSobolevENorm B k 2 (fun y => v₂ y i) := fun i =>
            FloerEndMap.Topo.enorm_congr (hae i)
          simp_rw [heq]; exact hbd2'
      · push_neg at hhi hlo
        have hB_mid : B ⊆ U_mid := fun y hy => by
          have hc := hball_coord y hy
          exact ⟨hc.1, ⟨by linarith [(abs_lt.1 hc.2.1).1], by linarith [(abs_lt.1 hc.2.1).2]⟩⟩
        have hUmid_sub : U_mid ⊆ Tube.box (-1) 2 (-(L / 2 + 4)) (L / 2 + 4) := fun y hy =>
          ⟨hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
        obtain ⟨h1_mid, h2_mid, hbd1_mid, hbd2_mid⟩ := hv12_box_bd U_mid
          (isOpen_box (-1) 2 (-3) 3) hUmid_sub
        obtain ⟨h1_mul_s, h1_mul_b⟩ := hst1 v₁ h1_mid
        obtain ⟨h2_mul_s, h2_mul_b⟩ := hst2 v₂ h2_mid
        have hvL_mid_ae : ∀ i, (fun y => vL y i) =ᵐ[volume.restrict U_mid]
            (fun y => floerStep (y 1) * v₁ y i + (1 - floerStep (y 1)) * v₂ y i) := fun i => by
          filter_upwards [ae_restrict_mem (isOpen_box (-1) 2 (-3) 3).measurableSet] with y hy
          have hy_abs : |y 1| ≤ L / 2 + 4 := by
            rw [abs_le]; constructor <;> linarith [hy.2.1, hy.2.2]
          exact congrFun (hvL_formula y hy_abs).2 i
        have hvL_mid_sob : ∀ i, IsChartSobolev U_mid k 2 (fun y => vL y i) := fun i => by
          have hadd := FloerLinearization.Continuity.Norms.TgtPatch.sob_add
            (isOpen_box (-1) 2 (-3) 3) (h1_mul_s i) (h2_mul_s i)
          obtain ⟨G, hG⟩ := hadd
          exact ⟨G, fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ (hvL_mid_ae i).symm _).1 (hG ab hab).1, (hG ab hab).2⟩⟩
        refine ⟨fun i => FloerLinearization.Continuity.Norms.TgtPatch.sob_res
          isOpen_ball hB_mid (hvL_mid_sob i), ?_⟩
        have hres : (∑ i, chartSobolevENorm B k 2 (fun y => vL y i)) ≤
            ∑ i, chartSobolevENorm U_mid k 2 (fun y => vL y i) :=
          Finset.sum_le_sum fun i _ =>
            enorm_res (isOpen_box (-1) 2 (-3) 3) isOpen_ball hB_mid (hvL_mid_sob i)
        have hcongr : ∀ i, chartSobolevENorm U_mid k 2 (fun y => vL y i) =
            chartSobolevENorm U_mid k 2
              (fun y => floerStep (y 1) * v₁ y i + (1 - floerStep (y 1)) * v₂ y i) := fun i =>
          FloerEndMap.Topo.enorm_congr (hvL_mid_ae i)
        have htri : (∑ i, chartSobolevENorm U_mid k 2 (fun y => vL y i)) ≤
            (∑ i, chartSobolevENorm U_mid k 2 (fun y => floerStep (y 1) * v₁ y i)) +
            (∑ i, chartSobolevENorm U_mid k 2 (fun y => (1 - floerStep (y 1)) * v₂ y i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcongr i]
          exact enorm_add (isOpen_box (-1) 2 (-3) 3) (h1_mul_s i) (h2_mul_s i)
        have hC1_le : ENNReal.ofReal C_st1 ≤ ENNReal.ofReal C_st :=
          ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
        have hC2_le : ENNReal.ofReal C_st2 ≤ ENNReal.ofReal C_st :=
          ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
        calc
          (∑ i, chartSobolevENorm B k 2 (fun y => vL y i))
              ≤ (∑ i, chartSobolevENorm U_mid k 2 (fun y => floerStep (y 1) * v₁ y i)) +
                (∑ i, chartSobolevENorm U_mid k 2 (fun y => (1 - floerStep (y 1)) * v₂ y i)) :=
                hres.trans htri
          _ ≤ ENNReal.ofReal C_st * (∑ i, chartSobolevENorm U_mid k 2 (fun y => v₁ y i)) +
              ENNReal.ofReal C_st * (∑ i, chartSobolevENorm U_mid k 2 (fun y => v₂ y i)) :=
                add_le_add (h1_mul_b.trans (mul_le_mul_right' hC1_le _))
                  (h2_mul_b.trans (mul_le_mul_right' hC2_le _))
          _ ≤ ENNReal.ofReal C_st * ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) +
              ENNReal.ofReal C_st * ENNReal.ofReal (Real.exp (-(δ / 2) * L) * ((K_tail + 1) * Real.exp (4 * δ))) :=
                add_le_add (mul_le_mul_left' hbd1_mid _) (mul_le_mul_left' hbd2_mid _)
          _ = ENNReal.ofReal (M_fac * Real.exp (-(δ / 2) * L)) := by
                rw [← ENNReal.ofReal_mul hCst_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; dsimp only [M_fac]; ring
          _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hexp_small
  refine ⟨fun y hy => ?_, hc1, hc2, hcL, hsob1, hsob2, hvL_sob_bd.1, hbd1', hbd2', hvL_sob_bd.2⟩
  have hy_abs : |y 1| ≤ L / 2 + 4 := by linarith [(hball_coord y hy).2.2]
  exact ⟨(A.exp_log (y 0 : FloerTime) _ (hu1_in y hy_abs).1).2.symm,
    (A.exp_log (y 0 : FloerTime) _ (hu2_in y hy_abs).1).2.symm,
    (A.exp_log (y 0 : FloerTime) _ (hvL_formula y hy_abs).1).2.symm⟩

end HalfNeckDecay

/-! ### 4. Exponential decay for half-neck cutoff-derivative terms -/

section CutShift

/-- Exponential decay `C_cut * exp(-δ * L) * floerTailNorm k δ N₁ g` for a half-neck
cutoff-derivative term `a (w 1 - L / 2) • g !₂[w 0, 2 * L - w 1]` where `a` is smooth
and supported in `[1, 2]`. -/
theorem floerTailNorm_cut_shift_le {n m k : ℕ} {δ N₁ N₂ : ℝ}
    (hmk : m ≤ k) (hδ : 0 < δ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_supp : ∀ s : ℝ, s ∉ Icc (1 : ℝ) 2 → a s = 0) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ (L : ℝ), 2 * (max N₁ N₂ + 4) ≤ L →
      ∀ (f g : PlaneCoord → Fin n → ℝ),
        IsFloerTail m δ N₂ f → IsFloerTail k δ N₁ g →
        (∀ᵐ w ∂volume.restrict (endStrip N₂),
          f w = a (w 1 - L / 2) • g !₂[w 0, 2 * L - w 1]) →
        floerTailNorm m δ N₂ f ≤ C_cut * Real.exp (-(δ * L)) * floerTailNorm k δ N₁ g := by
  let U₀ : Set PlaneCoord := Tube.box (-1) 2 0 3
  obtain ⟨C_a, hCa_pos, ha_mult⟩ := smul_smooth_enorm_bound (n := n) (m := m)
    (isOpen_box (-1) 2 0 3) (isCompact_closure_box (-1) 2 0 3)
    (a := fun y => a (y 1))
    (ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
  let C_cut : ℝ := Real.exp (5 * δ) * C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) + 1
  have hCcut_pos : 0 < C_cut := by
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨C_cut, hCcut_pos, fun L hL f g hf hg hfg => ?_⟩
  have hN1_le : N₁ + 4 ≤ L / 2 := by linarith [le_max_left N₁ N₂]
  have hN2_le : N₂ + 4 ≤ L / 2 := by linarith [le_max_right N₁ N₂]
  obtain ⟨J, hJ, hJfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hf
  -- On `endStrip N₂`, `f = 0` a.e. outside `L / 2 + 1 ≤ w 1 ≤ L / 2 + 2`
  let U_lo : Set PlaneCoord := {w : PlaneCoord | N₂ < w 1 ∧ w 1 < L / 2 + 1}
  let U_hi : Set PlaneCoord := {w : PlaneCoord | L / 2 + 2 < w 1}
  have hO_lo : IsOpen U_lo :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hO_hi : IsOpen U_hi :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hsub_lo : U_lo ⊆ endStrip N₂ := fun _ hw => hw.1
  have hsub_hi : U_hi ⊆ endStrip N₂ := fun w hw => by show N₂ < w 1; linarith [show L / 2 + 2 < w 1 from hw]
  have hJ_lo : ∀ i ab, ab ∈ chartMultiIndices m → ∀ᵐ w ∂volume.restrict U_lo, J i ab w = 0 := by
    intro i ab hab
    have hf0 : (fun w => f w i) =ᵐ[volume.restrict U_lo] (0 : PlaneCoord → ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_lo hfg,
        ae_restrict_mem hO_lo.measurableSet] with w hw hmem
      rw [hw]; simp [ha_supp (w 1 - L / 2) (fun h => by linarith [h.1, hmem.2])]
    have hwJ := Tube.word_restrict hO_lo (Seminorm.isOpen_endStrip' N₂) hsub_lo _ _ _ (hJ i ab hab).1
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hO_lo _ _ _ _ ((chartWeakDerivWord_congr _ _ hf0 _).1 hwJ)
      (chartWeakDerivWord_zero U_lo (chartDirectionWord ab) Filter.EventuallyEq.rfl)
  have hJ_hi : ∀ i ab, ab ∈ chartMultiIndices m → ∀ᵐ w ∂volume.restrict U_hi, J i ab w = 0 := by
    intro i ab hab
    have hf0 : (fun w => f w i) =ᵐ[volume.restrict U_hi] (0 : PlaneCoord → ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_hi hfg,
        ae_restrict_mem hO_hi.measurableSet] with w hw hmem
      rw [hw]; simp [ha_supp (w 1 - L / 2) (fun h => by linarith [h.2, show L / 2 + 2 < w 1 from hmem])]
    have hwJ := Tube.word_restrict hO_hi (Seminorm.isOpen_endStrip' N₂) hsub_hi _ _ _ (hJ i ab hab).1
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hO_hi _ _ _ _ ((chartWeakDerivWord_congr _ _ hf0 _).1 hwJ)
      (chartWeakDerivWord_zero U_hi (chartDirectionWord ab) Filter.EventuallyEq.rfl)
  -- Restrict to `B_cut = Tube.box (-1) 2 (L / 2) (L / 2 + 3)`
  let B_cut : Set PlaneCoord := Tube.box (-1) 2 (L / 2) (L / 2 + 3)
  have hO_cut : IsOpen B_cut := isOpen_box (-1) 2 (L / 2) (L / 2 + 3)
  have hsub_cut : B_cut ⊆ endStrip N₂ := fun w hw => by show N₂ < w 1; linarith [hw.2.1]
  -- `g` restricted to `B_src = Tube.box (-1) 2 (3 * L / 2 - 3) (3 * L / 2)`
  let B_src : Set PlaneCoord := Tube.box (-1) 2 (3 * L / 2 - 3) (3 * L / 2)
  have hO_src : IsOpen B_src := isOpen_box (-1) 2 (3 * L / 2 - 3) (3 * L / 2)
  obtain ⟨hg_sob_src, hg_bd_src⟩ := box_enorm_le_exp_tail hδ.le (by linarith) (by linarith)
    hO_src Subset.rfl hg
  -- Map `y ∈ U₀` to `y + !₂[0, L / 2] ∈ B_cut` and to `!₂[y 0, 3 * L / 2 - y 1] ∈ B_src`
  let g_u0 : PlaneCoord → Fin n → ℝ := fun y => g !₂[y 0, 3 * L / 2 - y 1]
  have hgu0_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => g_u0 y i) ∧
      chartSobolevENorm U₀ k 2 (fun y => g_u0 y i) ≤
        chartSobolevENorm B_src k 2 (fun z => g z i) := by
    intro i
    let U₀_rf : Set PlaneCoord := reflectAt false '' U₀
    have hO_rf : IsOpen U₀_rf := by
      obtain ⟨E, hE⟩ := refl_iso false
      have heq : U₀_rf = E '' U₀ := by ext x; simp [U₀_rf, hE]
      rw [heq]; exact E.toHomeomorph.isOpenMap U₀ (isOpen_box (-1) 2 0 3)
    have hpre_sh : (fun x : PlaneCoord => x + !₂[0, 3 * L / 2]) ⁻¹' B_src = U₀_rf := by
      ext x
      constructor
      · intro hx
        have hx' : x + !₂[0, 3 * L / 2] ∈ B_src := hx
        refine ⟨reflectAt false x, ?_, by ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring⟩
        have h0 : (reflectAt false x) 0 = x 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false x) 1 = -x 1 := by simp [reflectAt, planeDir]; ring
        have hx0 : (x + !₂[0, 3 * L / 2]) 0 = x 0 := by simp
        have hx1 : (x + !₂[0, 3 * L / 2]) 1 = x 1 + 3 * L / 2 := by simp
        exact ⟨⟨by rw [h0, ← hx0]; exact hx'.1.1, by rw [h0, ← hx0]; exact hx'.1.2⟩,
          ⟨by rw [h1]; linarith [hx1 ▸ hx'.2.2], by rw [h1]; linarith [hx1 ▸ hx'.2.1]⟩⟩
      · rintro ⟨y, hy, rfl⟩
        change reflectAt false y + !₂[0, 3 * L / 2] ∈ B_src
        have h0 : (reflectAt false y + !₂[0, 3 * L / 2]) 0 = y 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false y + !₂[0, 3 * L / 2]) 1 = 3 * L / 2 - y 1 := by
          simp [reflectAt, planeDir]; ring
        exact ⟨⟨by rw [h0]; exact hy.1.1, by rw [h0]; exact hy.1.2⟩,
          ⟨by rw [h1]; linarith [hy.2.2], by rw [h1]; linarith [hy.2.1]⟩⟩
    have hsh_sob := sob_shift hO_src !₂[0, 3 * L / 2] (hg_sob_src i)
    have hsh_en := enorm_shift hO_src !₂[0, 3 * L / 2] k (fun z => g z i)
    rw [hpre_sh] at hsh_sob hsh_en
    have hrf := refl_sob false hO_rf (isOpen_box (-1) 2 0 3)
      (fun y hy => Set.mem_image_of_mem _ hy) hsh_sob
    have hfun : (fun y => g_u0 y i) =
        fun y => g (reflectAt false y + !₂[0, 3 * L / 2]) i := by
      funext y
      refine congrFun (congrArg g ?_) i
      ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
    rw [hfun]
    exact ⟨hrf.1, hrf.2.trans hsh_en⟩
  have hgu0_m : ∀ i, IsChartSobolev U₀ m 2 (fun y => g_u0 y i) := fun i =>
    FloerLinearization.Continuity.Norms.TgtPatch.sob_mono hmk (hgu0_sob i).1
  obtain ⟨hprod_sob, hprod_bd⟩ := ha_mult g_u0 hgu0_m
  -- Shift `a (y 1) * g_u0 y i` from `U₀` to `B_cut` via `w ↦ w + !₂[0, -L / 2]`
  have hpre_cut : (fun w : PlaneCoord => w + !₂[0, -(L / 2)]) ⁻¹' U₀ = B_cut := by
    ext w
    have h0 : (w + !₂[0, -(L / 2)]) 0 = w 0 := by simp
    have h1 : (w + !₂[0, -(L / 2)]) 1 = w 1 - L / 2 := by simp [sub_eq_add_neg]
    simp only [Set.mem_preimage, U₀, B_cut, Tube.box, Set.mem_setOf_eq, h0, h1, mem_Ioo]
    constructor
    · rintro ⟨h0', h1'⟩; exact ⟨h0', by linarith [h1'.1], by linarith [h1'.2]⟩
    · rintro ⟨h0', h1'⟩; exact ⟨h0', by linarith [h1'.1], by linarith [h1'.2]⟩
  have hf_cut_ae : ∀ i, (fun w => f w i) =ᵐ[volume.restrict B_cut]
      (fun w => a ((w + !₂[0, -(L / 2)]) 1) * g_u0 (w + !₂[0, -(L / 2)]) i) := fun i => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cut hfg] with w hw
    rw [hw]
    have h0 : (w + !₂[0, -(L / 2)]) 0 = w 0 := by simp
    have h1 : (w + !₂[0, -(L / 2)]) 1 = w 1 - L / 2 := by simp [sub_eq_add_neg]
    have h2 : 3 * L / 2 - (w 1 - L / 2) = 2 * L - w 1 := by ring
    simp only [Pi.smul_apply, smul_eq_mul, g_u0, h0, h1, h2]
  have hf_cut_sob : ∀ i, IsChartSobolev B_cut m 2 (fun w => f w i) ∧
      chartSobolevENorm B_cut m 2 (fun w => f w i) ≤
        chartSobolevENorm U₀ m 2 (fun y => a (y 1) * g_u0 y i) := by
    intro i
    have hsh_s := sob_shift (isOpen_box (-1) 2 0 3) !₂[0, -(L / 2)] (hprod_sob i)
    have hsh_e := enorm_shift (isOpen_box (-1) 2 0 3) !₂[0, -(L / 2)] m
      (fun y => a (y 1) * g_u0 y i)
    rw [hpre_cut] at hsh_s hsh_e
    obtain ⟨G', hG'⟩ := hsh_s
    refine ⟨⟨G', fun ab hab =>
      ⟨(chartWeakDerivWord_congr _ _ (hf_cut_ae i).symm _).1 (hG' ab hab).1, (hG' ab hab).2⟩⟩, ?_⟩
    rw [FloerEndMap.Topo.enorm_congr (hf_cut_ae i)]
    exact hsh_e
  -- Bound `floerTailJetPow m δ N₂ J` using `B_cut` and vanishing on `U_lo ∪ U_hi`
  have hzero_N2 : volume {w : PlaneCoord | w 1 = N₂} = 0 := by
    let S : Submodule ℝ PlaneCoord :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
    have hS_ne : S ≠ ⊤ := by
      intro h
      have hmem : planeDir 1 ∈ S := by rw [h]; trivial
      have h1 : (planeDir 1) 1 = 0 := hmem
      simp [planeDir] at h1
    have htr : ({w : PlaneCoord | w 1 = N₂} : Set PlaneCoord) =
        (fun w : PlaneCoord => w + !₂[0, -N₂]) ⁻¹' (S : Set PlaneCoord) := by
      ext w; change w 1 = N₂ ↔ (w + !₂[0, -N₂]) 1 = 0; simp; constructor <;> intro h <;> linarith
    rw [htr, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hS_ne
  let E_mid : Set PlaneCoord := endPeriod N₂ ∩ {w : PlaneCoord | L / 2 + 1 ≤ w 1 ∧ w 1 ≤ L / 2 + 2}
  have hEmid_sub : E_mid ⊆ B_cut := fun w hw =>
    ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2.1]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hEmid_meas : MeasurableSet E_mid := by
    have c0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have c1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((measurableSet_le measurable_const c0.measurable).inter
      ((measurableSet_lt c0.measurable measurable_const).inter
        (measurableSet_le measurable_const c1.measurable))).inter
      ((measurableSet_le measurable_const c1.measurable).inter
        (measurableSet_le c1.measurable measurable_const))
  have hJ_int : ∀ i ab, ab ∈ chartMultiIndices m →
      ∫⁻ w in endPeriod N₂, Tube.wsq δ (J i ab) w ≤
        ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
          ∫⁻ w in B_cut, ENNReal.ofReal ((J i ab w) ^ 2) := by
    intro i ab hab
    have hsplit : ∫⁻ w in endPeriod N₂, Tube.wsq δ (J i ab) w ≤
        ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w := by
      have hlo0 : ∫⁻ w in endPeriod N₂ ∩ U_lo, Tube.wsq δ (J i ab) w = 0 := by
        refine (lintegral_eq_zero_iff' ?_).2 ?_
        · exact ((hJ i ab hab).2.2.mono_measure
            (Measure.restrict_mono (Set.inter_subset_right.trans hsub_lo) le_rfl)).aemeasurable.pow_const 2
            |>.mul (Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable
            |>.ennreal_ofReal
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hJ_lo i ab hab)] with w hw
          simp [Tube.wsq, hw]
      have hhi0 : ∫⁻ w in endPeriod N₂ ∩ U_hi, Tube.wsq δ (J i ab) w = 0 := by
        refine (lintegral_eq_zero_iff' ?_).2 ?_
        · exact ((hJ i ab hab).2.2.mono_measure
            (Measure.restrict_mono (Set.inter_subset_right.trans hsub_hi) le_rfl)).aemeasurable.pow_const 2
            |>.mul (Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable.aemeasurable
            |>.ennreal_ofReal
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hJ_hi i ab hab)] with w hw
          simp [Tube.wsq, hw]
      have hbd0 : ∫⁻ w in {w : PlaneCoord | w 1 = N₂}, Tube.wsq δ (J i ab) w = 0 := by
        rw [Measure.restrict_eq_zero.2 hzero_N2]; simp
      have hcov : endPeriod N₂ ⊆ (endPeriod N₂ ∩ U_lo) ∪ (endPeriod N₂ ∩ U_hi) ∪
          {w : PlaneCoord | w 1 = N₂} ∪ E_mid := by
        intro w hw
        by_cases heq : w 1 = N₂
        · exact Or.inl (Or.inr heq)
        · have hgt : N₂ < w 1 := lt_of_le_of_ne hw.2.2 (Ne.symm heq)
          by_cases h1 : w 1 < L / 2 + 1
          · exact Or.inl (Or.inl (Or.inl ⟨hw, hgt, h1⟩))
          · by_cases h2 : L / 2 + 2 < w 1
            · exact Or.inl (Or.inl (Or.inr ⟨hw, h2⟩))
            · exact Or.inr ⟨hw, le_of_not_gt h1, le_of_not_gt h2⟩
      calc
        ∫⁻ w in endPeriod N₂, Tube.wsq δ (J i ab) w
            ≤ ∫⁻ w in (endPeriod N₂ ∩ U_lo) ∪ (endPeriod N₂ ∩ U_hi) ∪
                {w : PlaneCoord | w 1 = N₂} ∪ E_mid, Tube.wsq δ (J i ab) w :=
              lintegral_mono_set hcov
        _ ≤ ((∫⁻ w in endPeriod N₂ ∩ U_lo, Tube.wsq δ (J i ab) w) +
              (∫⁻ w in endPeriod N₂ ∩ U_hi, Tube.wsq δ (J i ab) w)) +
              (∫⁻ w in {w : PlaneCoord | w 1 = N₂}, Tube.wsq δ (J i ab) w) +
              (∫⁻ w in E_mid, Tube.wsq δ (J i ab) w) := by
              refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
              refine (lintegral_union_le _ _ _).trans (add_le_add ?_ le_rfl)
              exact lintegral_union_le _ _ _
        _ = ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w := by rw [hlo0, hhi0, hbd0]; simp
    refine hsplit.trans ?_
    have hwt : ∫⁻ w in E_mid, Tube.wsq δ (J i ab) w ≤
        ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
          ∫⁻ w in E_mid, ENNReal.ofReal ((J i ab w) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hEmid_meas fun w hw => ?_
      rw [Tube.wsq_eq, mul_comm]
      exact mul_le_mul_right'
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw.2.2 (by positivity)))) _
    exact hwt.trans (mul_le_mul_left' (lintegral_mono_set hEmid_sub) _)
  -- Put everything together into `floerTailNorm m δ N₂ f`
  have hnn_g : 0 ≤ floerTailNorm k δ N₁ g := ENNReal.toReal_nonneg
  rw [Seminorm.floerTailNorm_eq hJ]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← Seminorm.floerTailJetPow_eq hJ]
  have hjet_cut : ∀ i : Fin n,
      ∑ ab ∈ chartMultiIndices m, ∫⁻ w in B_cut, ENNReal.ofReal ((J i ab w) ^ 2) ≤
        chartSobolevENorm B_cut m 2 (fun w => f w i) ^ 2 := fun i => by
    have h := jets_sq_le (Seminorm.isOpen_endStrip' N₂) hO_cut
      (p := fun w => f w i) (J := J i) (fun ab hab => (hJ i ab hab).1)
      (hf_cut_sob i).1 Filter.EventuallyEq.rfl
    rwa [inter_eq_left.2 hsub_cut] at h
  have hsum_cut : (∑ i : Fin n, chartSobolevENorm B_cut m 2 (fun w => f w i)) ≤
      ENNReal.ofReal C_a *
        (ENNReal.ofReal (Real.exp (-(δ * (3 * L / 2 - 3)))) *
          ((n : ℝ≥0∞) * (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (floerTailNorm k δ N₁ g))) := by
    calc
      (∑ i : Fin n, chartSobolevENorm B_cut m 2 (fun w => f w i))
          ≤ ∑ i : Fin n, chartSobolevENorm U₀ m 2 (fun y => a (y 1) * g_u0 y i) :=
            Finset.sum_le_sum fun i _ => (hf_cut_sob i).2
      _ ≤ ENNReal.ofReal C_a * ∑ i : Fin n, chartSobolevENorm U₀ m 2 (fun y => g_u0 y i) :=
            hprod_bd
      _ ≤ ENNReal.ofReal C_a * ∑ i : Fin n, chartSobolevENorm U₀ k 2 (fun y => g_u0 y i) :=
            mul_le_mul_left' (Finset.sum_le_sum fun i _ =>
              FloerLinearization.Continuity.Norms.TgtPatch.enorm_mono hmk _) _
      _ ≤ ENNReal.ofReal C_a * ∑ i : Fin n, chartSobolevENorm B_src k 2 (fun z => g z i) :=
            mul_le_mul_left' (Finset.sum_le_sum fun i _ => (hgu0_sob i).2) _
      _ ≤ _ := mul_le_mul_left' hg_bd_src _
  have hpow_le : floerTailJetPow m δ N₂ J ≤
      ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
        (∑ i : Fin n, chartSobolevENorm B_cut m 2 (fun w => f w i)) ^ 2 := by
    calc
      floerTailJetPow m δ N₂ J
          ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
              ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
                ∫⁻ w in B_cut, ENNReal.ofReal ((J i ab w) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hJ_int i ab hab
      _ = ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
            ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
              ∫⁻ w in B_cut, ENNReal.ofReal ((J i ab w) ^ 2) := by
            simp only [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
            ∑ i : Fin n, chartSobolevENorm B_cut m 2 (fun w => f w i) ^ 2 :=
            mul_le_mul_left' (Finset.sum_le_sum fun i _ => hjet_cut i) _
      _ ≤ ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) *
            (∑ i : Fin n, chartSobolevENorm B_cut m 2 (fun w => f w i)) ^ 2 :=
            mul_le_mul_left' (FloerLinearization.Continuity.Norms.TgtTail.sq_sum_le _ _) _
  refine hpow_le.trans ?_
  have hsq : ENNReal.ofReal (Real.exp (2 * δ * (L / 2 + 2))) =
      ENNReal.ofReal (Real.exp (δ * (L / 2 + 2))) ^ 2 := by
    rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  rw [hsq, ← mul_pow]
  refine pow_le_pow_left' ?_ 2
  refine (mul_le_mul_left' hsum_cut _).trans ?_
  have h3_eq : (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
  rw [h3_eq, show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm]
  have hprod_eq : ENNReal.ofReal (Real.exp (δ * (L / 2 + 2))) *
      (ENNReal.ofReal C_a *
        (ENNReal.ofReal (Real.exp (-(δ * (3 * L / 2 - 3)))) *
          (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (floerTailNorm k δ N₁ g)))) =
      ENNReal.ofReal ((Real.exp (5 * δ) * C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ))) *
        Real.exp (-(δ * L)) * floerTailNorm k δ N₁ g) := by
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hCa_pos.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hexp : Real.exp (δ * (L / 2 + 2)) * Real.exp (-(δ * (3 * L / 2 - 3))) =
        Real.exp (5 * δ) * Real.exp (-(δ * L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (δ * (L / 2 + 2)) * (C_a * (Real.exp (-(δ * (3 * L / 2 - 3))) *
          ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) * floerTailNorm k δ N₁ g)))
          = (Real.exp (δ * (L / 2 + 2)) * Real.exp (-(δ * (3 * L / 2 - 3)))) *
              (C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) * floerTailNorm k δ N₁ g) := by ring
      _ = (Real.exp (5 * δ) * Real.exp (-(δ * L))) *
            (C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) * floerTailNorm k δ N₁ g) := by rw [hexp]
      _ = Real.exp (5 * δ) * C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) *
            Real.exp (-(δ * L)) * floerTailNorm k δ N₁ g := by ring
  rw [hprod_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5_le : Real.exp (5 * δ) * C_a * ((n : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) ≤ C_cut := by
    dsimp only [C_cut]
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h5_le (Real.exp_pos _).le) hnn_g

end CutShift

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay

end
