import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
# The critical Sobolev embedding `W^{1,2}(U) ↪ L^q(V)`, `q < ∞`, in two variables

Adams–Fournier, Theorem 5.4 (the critical case); used in Pardon, arXiv:1309.2370v6, §B.4 and
Remark C.4.2.  For `p ∈ (1, ∞)` the condition `(s - j) p = 2` forces `s = j + 1` and `p = 2`.
The derivatives of order `≤ j` are mollified and cut off; for compactly supported smooth functions
the Gagliardo–Nirenberg–Sobolev inequality with the exponent `2q/(q+2) < 2` and Hölder's
inequality give a bound in `L^q`, and Fatou's lemma passes to the limit.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Critical

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds)
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology Manifold

/-- Iterated directional derivatives of a smooth function are smooth. -/
theorem wordDeriv_smooth {g : PlaneCoord → ℝ} (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    ∀ (w : List PlaneCoord) (m : ℕ), ContDiff ℝ m (chartWordDeriv w g)
  | [], m => hg m
  | v :: w, m => by
      have h1 : ContDiff ℝ ((m + 1 : ℕ)) (chartWordDeriv w g) := wordDeriv_smooth hg w (m + 1)
      have h2 : ContDiff ℝ m (fderiv ℝ (chartWordDeriv w g)) :=
        h1.fderiv_right (by push_cast; exact le_rfl)
      exact h2.clm_apply contDiff_const

theorem wordDeriv_swap {g : PlaneCoord → ℝ} (hg : ∀ m : ℕ, ContDiff ℝ m g)
    (v v' : PlaneCoord) (l : List PlaneCoord) :
    chartWordDeriv (v :: v' :: l) g = chartWordDeriv (v' :: v :: l) g := by
  funext x
  set h := chartWordDeriv l g with hh
  have h2 : ContDiff ℝ 2 h := by
    have := wordDeriv_smooth hg l 2
    simpa using this
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have key : ∀ a b : PlaneCoord,
      fderiv ℝ (fun y => fderiv ℝ h y b) x a = fderiv ℝ (fderiv ℝ h) x a b := by
    intro a b
    rw [fderiv_clm_apply (hd x) (differentiableAt_const b)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ h y v') x v = fderiv ℝ (fun y => fderiv ℝ h y v) x v'
  rw [key, key]
  exact second_derivative_symmetric (f := h) (f' := fderiv ℝ h)
    (fun y => ((h2.differentiable (by norm_num)) y).hasFDerivAt) (hd x).hasFDerivAt v v'

theorem wordDeriv_cons_replicate {g : PlaneCoord → ℝ} (hg : ∀ m : ℕ, ContDiff ℝ m g)
    (u v : PlaneCoord) (l : List PlaneCoord) :
    ∀ a : ℕ, chartWordDeriv (List.replicate a u ++ v :: l) g =
      chartWordDeriv (v :: (List.replicate a u ++ l)) g
  | 0 => rfl
  | a + 1 => by
      have ih := wordDeriv_cons_replicate hg u v l a
      have e : chartWordDeriv (List.replicate (a + 1) u ++ v :: l) g =
          chartWordDeriv (u :: v :: (List.replicate a u ++ l)) g := by
        rw [List.replicate_succ, List.cons_append]
        funext x
        show fderiv ℝ (chartWordDeriv (List.replicate a u ++ v :: l) g) x u =
          fderiv ℝ (chartWordDeriv (v :: (List.replicate a u ++ l)) g) x u
        rw [ih]
      rw [e, wordDeriv_swap hg, List.replicate_succ, List.cons_append]

/-- A linear functional on the plane is bounded by its values on the two directions. -/
theorem norm_clm_le (L : PlaneCoord →L[ℝ] ℝ) :
    ‖L‖ ≤ ‖L (planeDir 0)‖ + ‖L (planeDir 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun y => ?_
  have hy : y = y 0 • planeDir 0 + y 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir]
  have hc : ∀ i : Fin 2, ‖y i‖ ≤ ‖y‖ := by
    intro i
    rw [EuclideanSpace.norm_eq]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i))
  calc ‖L y‖ = ‖y 0 * L (planeDir 0) + y 1 * L (planeDir 1)‖ := by
        conv_lhs => rw [hy]
        rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    _ ≤ ‖y 0‖ * ‖L (planeDir 0)‖ + ‖y 1‖ * ‖L (planeDir 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖y‖ * ‖L (planeDir 0)‖ + ‖y‖ * ‖L (planeDir 1)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hc 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hc 1) (norm_nonneg _))
    _ = (‖L (planeDir 0)‖ + ‖L (planeDir 1)‖) * ‖y‖ := by ring

set_option maxHeartbeats 1000000 in
theorem chartSobolevEmbedLqCritical :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
      ∀ (s j : ℕ) (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
        ((s : ℝ) - (j : ℝ)) * p.toReal = 2 →
        ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
          HasChartWeakJet U s p f G → ∀ ab ∈ chartMultiIndices j,
          eLpNorm (G ab) q (volume.restrict V) ≤
            ENNReal.ofReal (C * chartSobolevNorm U s p f) := by
  intro U V hU hV hVU s j p q hp hpq hq hsp
  -- the numerical condition
  have hp1 : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
    rwa [ENNReal.one_toReal] at h
  have hsj : s = j + 1 := by
    rcases lt_trichotomy s (j + 1) with h | h | h
    · have h1 : (s : ℝ) - j ≤ 0 := by
        have : (s : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 h
        linarith
      have := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith : (0 : ℝ) ≤ p.toReal)
      linarith
    · exact h
    · have h1 : (2 : ℝ) ≤ (s : ℝ) - j := by
        have : ((j + 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast h
        push_cast at this
        linarith
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ p.toReal)
      linarith
  have hpr : p.toReal = 2 := by
    rw [hsj] at hsp
    push_cast at hsp
    linarith
  have hp2 : p = 2 := by
    rw [← ENNReal.ofReal_toReal hp.2.ne, hpr]
    norm_num
  subst hp2
  subst hsj
  -- the exponents
  set q' : ℝ≥0 := q.toNNReal with hq'
  have hqq : (q' : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq.ne
  have h2q : (2 : ℝ≥0) ≤ q' := by
    have h : ((2 : ℝ≥0) : ℝ≥0∞) ≤ (q' : ℝ≥0∞) := by
      rw [hqq]
      simpa using hpq
    exact_mod_cast h
  have h2qr : (2 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast h2q
  set r : ℝ≥0 := 2 * q' / (q' + 2) with hr
  have hrr : (r : ℝ) = 2 * (q' : ℝ) / ((q' : ℝ) + 2) := by
    rw [hr]
    push_cast
    rfl
  have hr1 : (1 : ℝ≥0) ≤ r := by
    have h : (1 : ℝ) ≤ (r : ℝ) := by
      rw [hrr, le_div_iff₀ (by positivity)]
      linarith
    exact_mod_cast h
  have hr2 : (r : ℝ) < 2 := by
    rw [hrr, div_lt_iff₀ (by positivity)]
    linarith
  have hr2' : r ≤ 2 := by exact_mod_cast hr2.le
  have hfin : Module.finrank ℝ PlaneCoord = 2 := finrank_euclideanSpace_fin
  have hrn : (r : ℝ) < Module.finrank ℝ PlaneCoord := by
    rw [hfin]
    exact_mod_cast hr2
  -- the cut-off
  obtain ⟨δ, hδ, _, ε₀, hε₀, hball⟩ := exists_radius hU hVU
  set W : Set PlaneCoord := thickening (δ / 4) (closure V) with hW
  set K : Set PlaneCoord := cthickening (δ / 8) (closure V) with hKdef
  have hWo : IsOpen W := isOpen_thickening
  have hK : IsCompact K := hVU.1.cthickening
  have hKW : K ⊆ W := cthickening_subset_thickening' (by positivity) (by linarith) _
  have hdisj : Disjoint (thickening (δ / 8) (closure V))ᶜ (closure V) :=
    disjoint_compl_left_iff_subset.2 (self_subset_thickening (by positivity) _)
  obtain ⟨χm, hχ0, hχ1, hχI⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    isOpen_thickening.isClosed_compl isClosed_closure hdisj
  set χ : PlaneCoord → ℝ := fun x => χm x with hχdef
  have hχs : ∀ m : ℕ, ContDiff ℝ m χ := fun m =>
    (contMDiff_iff_contDiff.1 χm.contMDiff).of_le (by exact_mod_cast le_top)
  have hχsupp : Function.support χ ⊆ K := by
    intro x hx
    by_contra h
    apply hx
    exact hχ0 fun h' => h (thickening_subset_cthickening _ _ h')
  have hχt : tsupport χ ⊆ K := closure_minimal hχsupp isClosed_cthickening
  have hχc : HasCompactSupport χ := hK.of_isClosed_subset isClosed_closure hχt
  obtain ⟨M, hM⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous
    ((hχs 1).continuous_fderiv le_rfl)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the constant
  set A : ℝ≥0∞ := (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure PlaneCoord) K r q' : ℝ≥0∞) *
    volume K ^ (1 / (r : ℝ) - 1 / 2) with hA
  have hAfin : A ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ?_ hK.measure_lt_top.ne)
    have hr0 : (0 : ℝ) < r := lt_of_lt_of_le one_pos (by exact_mod_cast hr1)
    have : (1 : ℝ) / 2 ≤ 1 / r := one_div_le_one_div_of_le hr0 hr2.le
    linarith
  refine ⟨A.toReal * (2 + M) + 1, by positivity, fun f G hG ab hab => ?_⟩
  -- the three derivatives
  have hmem : ab.1 + ab.2 ≤ j := by
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    exact hab.2
  have hi : ∀ c : ℕ × ℕ, c.1 + c.2 ≤ j + 1 → c ∈ chartMultiIndices (j + 1) := by
    intro c hc
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h00 := hi ab (by omega)
  have h10 := hi (ab.1 + 1, ab.2) (by simp only; omega)
  have h01 := hi (ab.1, ab.2 + 1) (by simp only; omega)
  set N := chartSobolevNorm U (j + 1) 2 f with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNG : ∀ c ∈ chartMultiIndices (j + 1),
      eLpNorm (G c) 2 (volume.restrict U) ≤ ENNReal.ofReal N := by
    intro c hc
    have hb := (jetNormBounds U hU (j + 1) 2 hp G (fun d hd => (hG d hd).2)).1 c hc
    have e : N = (chartJetNormPow U (j + 1) 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
      rw [hN]
      unfold chartSobolevNorm chartSobolevENorm
      rw [weakJetNormAgreement_ae U hU (j + 1) 2 f G hG]
    rw [← e] at hb
    calc eLpNorm (G c) 2 (volume.restrict U)
        = ENNReal.ofReal (eLpNorm (G c) 2 (volume.restrict U)).toReal :=
          (ENNReal.ofReal_toReal (hG c hc).2.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal N := ENNReal.ofReal_le_ofReal hb
  have hfli : LocallyIntegrableOn f U volume := by
    have h0 := hi (0, 0) (by simp)
    have e : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h0).1
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (((hG (0, 0) h0).2.ae_eq e.symm).locallyIntegrable one_le_two)
  have hGli : ∀ c ∈ chartMultiIndices (j + 1), LocallyIntegrableOn (G c) U volume := fun c hc =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG c hc).2.locallyIntegrable one_le_two)
  -- the uniform bound for the mollifications
  have hbound : ∀ ε ∈ Set.Ioo 0 ε₀,
      eLpNorm (mollify U ε (G ab)) q (volume.restrict V) ≤
        ENNReal.ofReal ((A.toReal * (2 + M) + 1) * N) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hsm : ∀ c ∈ chartMultiIndices (j + 1), ∀ m : ℕ, ContDiff ℝ m (mollify U ε (G c)) :=
      fun c hc => mollify_contDiff U hU ε hε0 (G c) (hGli c hc)
    have hu : ∀ m : ℕ, ContDiff ℝ m (mollify U ε f) := mollify_contDiff U hU ε hε0 f hfli
    have hword : ∀ c ∈ chartMultiIndices (j + 1), ∀ x ∈ W,
        chartWordDeriv (chartDirectionWord c) (mollify U ε f) x = mollify U ε (G c) x :=
      fun c hc x hx => mollify_word hU hε0 hWo
        (fun y hy => (hball ε hε y hy).trans inter_subset_left) _ _ _ (hG c hc).1 x hx
    set m := mollify U ε (G ab) with hm
    set m0 := mollify U ε (G (ab.1 + 1, ab.2)) with hm0
    set m1 := mollify U ε (G (ab.1, ab.2 + 1)) with hm1
    have hder : ∀ x ∈ W, fderiv ℝ m x (planeDir 0) = m0 x ∧
        fderiv ℝ m x (planeDir 1) = m1 x := by
      intro x hx
      have e : m =ᶠ[𝓝 x] chartWordDeriv (chartDirectionWord ab) (mollify U ε f) := by
        filter_upwards [hWo.mem_nhds hx] with y hy
        exact (hword ab h00 y hy).symm
      rw [e.fderiv_eq]
      constructor
      · have hw : chartDirectionWord (ab.1 + 1, ab.2) = planeDir 0 :: chartDirectionWord ab := by
          simp [chartDirectionWord, List.replicate_succ]
        rw [hm0, ← hword _ h10 x hx, hw]
        rfl
      · have hw : chartDirectionWord (ab.1, ab.2 + 1) =
            List.replicate ab.1 (planeDir 0) ++ planeDir 1 ::
              List.replicate ab.2 (planeDir 1) := by
          simp [chartDirectionWord, List.replicate_succ]
        rw [hm1, ← hword _ h01 x hx, hw, wordDeriv_cons_replicate hu]
        rfl
    set w : PlaneCoord → ℝ := fun x => χ x * m x with hwdef
    have hws : ContDiff ℝ 1 w := (hχs 1).mul (hsm ab h00 1)
    have hwsupp : Function.support w ⊆ K := fun x hx =>
      hχsupp (left_ne_zero_of_mul hx)
    have hgns : eLpNorm w q' volume ≤
        (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure PlaneCoord) K r q' : ℝ≥0∞) *
          eLpNorm (fderiv ℝ w) r volume :=
      eLpNorm_le_eLpNorm_fderiv_of_le volume hws hwsupp hr1 hrn
        (by
          have h : (r : ℝ)⁻¹ - (Module.finrank ℝ PlaneCoord : ℝ)⁻¹ ≤ (q' : ℝ)⁻¹ := by
            rw [hfin, hrr]
            have : (q' : ℝ) ≠ 0 := by positivity
            refine le_of_eq ?_
            push_cast
            field_simp
            ring
          exact_mod_cast h)
        hK.isBounded
    have hdsupp : Function.support (fderiv ℝ w) ⊆ K :=
      (support_fderiv_subset ℝ).trans (closure_minimal hwsupp isClosed_cthickening)
    have hdcont : Continuous (fderiv ℝ w) := hws.continuous_fderiv le_rfl
    have hholder : eLpNorm (fderiv ℝ w) r volume ≤
        eLpNorm (fderiv ℝ w) 2 volume * volume K ^ (1 / (r : ℝ) - 1 / 2) := by
      have e : ∀ t : ℝ≥0∞, eLpNorm (fderiv ℝ w) t volume =
          eLpNorm (fderiv ℝ w) t (volume.restrict K) := by
        intro t
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet,
          Set.indicator_eq_self.2 hdsupp]
      rw [e, e 2]
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
        (p := (r : ℝ≥0∞)) (q := 2) (f := fderiv ℝ w) (by exact_mod_cast hr2')
        hdcont.aestronglyMeasurable
      simpa [Measure.restrict_apply_univ] using h
    have hpoint : ∀ x, ‖fderiv ℝ w x‖ ≤ ‖m0 x‖ + ‖m1 x‖ + M * ‖m x‖ := by
      intro x
      by_cases hx : x ∈ K
      · have hxW := hKW hx
        have hd : fderiv ℝ w x = χ x • fderiv ℝ m x + m x • fderiv ℝ χ x :=
          fderiv_mul ((hχs 1).differentiable le_rfl x) ((hsm ab h00 1).differentiable le_rfl x)
        have h1 : ‖χ x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          have := hχI x
          exact ⟨by linarith [this.1], this.2⟩
        have h2 : ‖fderiv ℝ m x‖ ≤ ‖m0 x‖ + ‖m1 x‖ := by
          have h := norm_clm_le (fderiv ℝ m x)
          rwa [(hder x hxW).1, (hder x hxW).2] at h
        rw [hd]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_smul_le (χ x) (fderiv ℝ m x)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) h1).trans h2)
        · refine (norm_smul_le (m x) (fderiv ℝ χ x)).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      · have h0 : fderiv ℝ w x = 0 := by
          by_contra h
          exact hx (hdsupp h)
        rw [h0, norm_zero]
        positivity
    have hmc : ∀ c ∈ chartMultiIndices (j + 1),
        AEStronglyMeasurable (fun x => ‖mollify U ε (G c) x‖) volume := fun c hc =>
      ((hsm c hc 0).continuous.norm).aestronglyMeasurable
    have hmn : ∀ c ∈ chartMultiIndices (j + 1),
        eLpNorm (fun x => ‖mollify U ε (G c) x‖) 2 volume ≤ ENNReal.ofReal N := by
      intro c hc
      rw [eLpNorm_norm]
      exact (mollify_eLpNorm_le U hU ε hε0 2 one_le_two _ (hG c hc).2).trans (hNG c hc)
    have htwo : eLpNorm (fderiv ℝ w) 2 volume ≤ ENNReal.ofReal ((2 + M) * N) := by
      have h := eLpNorm_mono_real (μ := volume) (p := 2) hpoint
      refine h.trans ?_
      have hsum : (fun x => ‖m0 x‖ + ‖m1 x‖ + M * ‖m x‖) =
          ((fun x => ‖m0 x‖) + fun x => ‖m1 x‖) + M • fun x => ‖m x‖ := rfl
      rw [hsum]
      refine (eLpNorm_add_le ((hmc _ h10).add (hmc _ h01)) ((hmc _ h00).const_smul M)
        one_le_two).trans ?_
      have hs : eLpNorm (M • fun x => ‖m x‖) 2 volume ≤ ENNReal.ofReal (M * N) := by
        rw [eLpNorm_const_smul, ENNReal.ofReal_mul hM0]
        refine mul_le_mul' (le_of_eq ?_) (hmn _ h00)
        exact Real.enorm_eq_ofReal hM0
      refine (add_le_add ((eLpNorm_add_le (hmc _ h10) (hmc _ h01) one_le_two).trans
        (add_le_add (hmn _ h10) (hmn _ h01))) hs).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add hN0 hN0, ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg hM0 hN0)]
      congr 1
      ring
    have hVw : eLpNorm m q (volume.restrict V) ≤ eLpNorm w q volume := by
      have e : m =ᵐ[volume.restrict V] w := by
        refine (ae_restrict_iff' hV.measurableSet).2 (ae_of_all _ fun x hx => ?_)
        have h1 : χ x = 1 := hχ1 (subset_closure hx)
        show m x = χ x * m x
        rw [h1, one_mul]
      rw [eLpNorm_congr_ae e]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    refine hVw.trans ?_
    rw [← hqq]
    refine hgns.trans ?_
    refine (mul_le_mul_left' (hholder.trans (mul_le_mul_right' htwo _)) _).trans ?_
    have e : (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure PlaneCoord) K r q' : ℝ≥0∞) *
        (ENNReal.ofReal ((2 + M) * N) * volume K ^ (1 / (r : ℝ) - 1 / 2)) =
        A * ENNReal.ofReal ((2 + M) * N) := by
      rw [hA]
      ring
    rw [e, ← ENNReal.ofReal_toReal hAfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    clear_value N A
    have e' : (A.toReal * (2 + M) + 1) * N = A.toReal * ((2 + M) * N) + N := by ring
    rw [e']
    exact le_add_of_nonneg_right hN0
  -- passage to the limit
  set ε : ℕ → ℝ := fun n => ε₀ / (n + 2) with hεdef
  have hεI : ∀ n, ε n ∈ Set.Ioo 0 ε₀ := fun n => by
    have h : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨div_pos hε₀ (by linarith), ?_⟩
    exact div_lt_self hε₀ (by linarith)
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hεI n).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hconv := (mollify_tendsto_eLpNorm U hU 2 hp (G ab) (hG ab h00).2).comp hεt
  have hVsub : V ⊆ U := subset_closure.trans hVU.2
  have hconvV : Tendsto (fun n => eLpNorm (mollify U (ε n) (G ab) - G ab) 2 (volume.restrict V))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => zero_le _) fun n => ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)
  have hmeas : ∀ n, AEStronglyMeasurable (mollify U (ε n) (G ab)) (volume.restrict V) := fun n =>
    (mollify_contDiff U hU (ε n) (hεI n).1 (G ab) (hGli ab h00) 0).continuous.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (G ab) (volume.restrict V) :=
    (hG ab h00).2.1.mono_measure (Measure.restrict_mono hVsub le_rfl)
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hmeas hGm
      hconvV).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (fun i => hmeas (ns i)) (G ab) hae).trans ?_
  exact liminf_le_of_frequently_le'
    (Eventually.of_forall fun i => hbound (ε (ns i)) (hεI (ns i))).frequently

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Critical
