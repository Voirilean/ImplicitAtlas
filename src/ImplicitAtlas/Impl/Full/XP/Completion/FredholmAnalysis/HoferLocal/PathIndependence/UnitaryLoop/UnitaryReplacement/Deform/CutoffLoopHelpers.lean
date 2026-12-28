import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Cutoff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Closeness
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.Reparam

/-!
# Helper lemmas for parametrized 2D cutoff deformation of a Floer stage loop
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

/-- Joint continuity of `(s, y) ↦ (γ s).map.outward b y` for a continuous stage loop `γ`. -/
theorem continuous_loop_outward {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) (b : Bool) :
    Continuous (fun z : unitInterval × PlaneCoord => (γ z.1).map.outward b z.2) := by
  letI : TopologicalSpace (FloerPair T p q) := tau T p q k δ
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  have hview : Continuous (fun s => (γ s).view) := continuous_induced_rng.1 hγ
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, y₀⟩
  rw [ContinuousAt, Filter.tendsto_def]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.1 hU
  haveI : RegularSpace T.M := inferInstance
  obtain ⟨K, ⟨hK_nhds, hK_closed⟩, hK_sub⟩ := (closed_nhds_basis _).mem_iff.1 (hU₀_open.mem_nhds hxU₀)
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.1 hK_nhds
  have hclV : closure V ⊆ U₀ := (closure_minimal hV_sub hK_closed).trans hK_sub
  let W : Set (T.M × T.M) := (U₀ ×ˢ U₀) ∪ ((closure V)ᶜ ×ˢ (closure V)ᶜ)
  have hW_open : IsOpen W :=
    (hU₀_open.prod hU₀_open).union (isClosed_closure.isOpen_compl.prod isClosed_closure.isOpen_compl)
  have hW_diag : ∀ m : T.M, (m, m) ∈ W := fun m => by
    by_cases hm : m ∈ closure V
    · exact Or.inl ⟨hclV hm, hclV hm⟩
    · exact Or.inr ⟨hm, hm⟩
  have hunif_nb := unif (γ s₀) W hW_open hW_diag
  have hunif_s : ∀ᶠ s in 𝓝 s₀, ∀ b' y, ((γ s₀).map.outward b' y, (γ s).map.outward b' y) ∈ W :=
    hview.continuousAt.eventually hunif_nb
  have hcont_y : Continuous ((γ s₀).map.outward b) := FloerEndMap.Tube.outward_cont (γ s₀).map b
  have hy_nhds : ∀ᶠ y in 𝓝 y₀, (γ s₀).map.outward b y ∈ V :=
    hcont_y.continuousAt.eventually (hV_open.mem_nhds hxV)
  have hprod : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (s₀, y₀),
      (∀ b' y, ((γ s₀).map.outward b' y, (γ z.1).map.outward b' y) ∈ W) ∧
        (γ s₀).map.outward b z.2 ∈ V := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hunif_s hy_nhds
  refine hprod.mono fun ⟨s, y⟩ ⟨hW_sy, hyV⟩ => ?_
  have hmem := hW_sy b y
  rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hU₀_sub h2
  · exact (h1 (subset_closure hyV)).elim

/-- Joint continuity of `(s, (t, r)) ↦ (γ s).map.u (t, r)` on `unitInterval × (FloerTime × ℝ)`. -/
theorem continuous_loop_u {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    Continuous (fun z : unitInterval × (FloerTime × ℝ) => (γ z.1).map.u z.2) := by
  have hout := continuous_loop_outward γ hγ true
  let qmap : unitInterval × (ℝ × ℝ) → unitInterval × (FloerTime × ℝ) :=
    fun z => (z.1, ((z.2.1 : FloerTime), z.2.2))
  have hq_quot : Topology.IsQuotientMap qmap := by
    have h1_open : IsOpenMap (fun t : ℝ => (t : FloerTime)) :=
      QuotientAddGroup.isOpenMap_coe
    have h1_surj : Function.Surjective (fun t : ℝ => (t : FloerTime)) :=
      QuotientAddGroup.mk_surjective
    have h1_cont : Continuous (fun t : ℝ => (t : FloerTime)) := continuous_quot_mk
    have hq_open : IsOpenMap qmap := IsOpenMap.id.prodMap (h1_open.prodMap IsOpenMap.id)
    have hq_surj : Function.Surjective qmap :=
      Function.surjective_id.prodMap (h1_surj.prodMap Function.surjective_id)
    have hq_cont : Continuous qmap :=
      continuous_id.prodMap (h1_cont.prodMap continuous_id)
    exact hq_open.isQuotientMap hq_cont hq_surj
  rw [hq_quot.continuous_iff]
  have hmk : Continuous (fun p : ℝ × ℝ => FloerEndMap.Tube.pt p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have heq : (fun z : unitInterval × (ℝ × ℝ) => (γ z.1).map.u ((z.2.1 : FloerTime), z.2.2)) =
      fun z => (γ z.1).map.outward true (FloerEndMap.Tube.pt z.2.1 z.2.2) := by
    funext ⟨s, t, r⟩
    simp [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one]
  change Continuous (fun z : unitInterval × (ℝ × ℝ) => (γ z.1).map.u ((z.2.1 : FloerTime), z.2.2))
  rw [heq]
  exact hout.comp (continuous_fst.prod_mk (hmk.comp continuous_snd))

/-- Multiplying a `FloerTailBound` function by a scalar `c` with `|c| ≤ 1` preserves the bound. -/
theorem floerTailBound_smul_le_one {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {B : ℝ≥0∞} {c : ℝ} (hc : |c| ≤ 1) (hf : FloerTailBound k δ N f B) :
    FloerTailBound k δ N (fun y => c • f y) B := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hword_smul : ∀ (w : List PlaneCoord) (u g : PlaneCoord → ℝ),
      chartWeakDerivWord (endStrip N) w u g →
      chartWeakDerivWord (endStrip N) w (fun y => c * u y) (fun y => c * g y) := by
    intro w
    induction w with
    | nil =>
      intro u g h
      filter_upwards [h] with y hy; simp [hy]
    | cons v w ih =>
      intro u g ⟨hmid, hw, hd⟩
      refine ⟨fun y => c * hmid y, ih u hmid hw,
        fun x hx => let ⟨s, hs, hi⟩ := hd.1 x hx; ⟨s, hs, hi.const_mul c⟩,
        fun x hx => let ⟨s, hs, hi⟩ := hd.2.1 x hx; ⟨s, hs, hi.const_mul c⟩, fun φ hφ => ?_⟩
      have h1 : (fun x => c * hmid x * fderiv ℝ φ x v) = fun x => c * (hmid x * fderiv ℝ φ x v) := by
        ext x; ring
      have h2 : (fun x => c * g x * φ x) = fun x => c * (g x * φ x) := by ext x; ring
      rw [h1, h2, integral_mul_left, integral_mul_left, hd.2.2 φ hφ, mul_neg]
  refine ⟨fun i ab y => c * G i ab y, fun i ab hab => ?_, lt_of_le_of_lt ?_ hlt⟩
  · refine ⟨hword_smul _ _ _ (hG i ab hab).1,
      fun y => by simp [(hG i ab hab).2.1 y],
      (hG i ab hab).2.2.const_mul c⟩
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    have hc2 : c ^ 2 ≤ 1 := by
      have h1 : |c| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg c]
      simpa [sq_abs] using h1
    have hexp : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
    have hsq : 0 ≤ (G i ab y) ^ 2 := sq_nonneg _
    calc (c * G i ab y) ^ 2 * Real.exp (2 * δ * y 1)
        = c ^ 2 * ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by ring
      _ ≤ 1 * ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg hsq hexp)
      _ = (G i ab y) ^ 2 * Real.exp (2 * δ * y 1) := one_mul _

/-- On a bounded open set `U` with `closure U ⊆ endStrip N`, `chartSobolevENorm U k 2 (f · i)` is
controlled by a constant (depending only on `U`) times `ε` from `FloerTailBound k δ N f (ofReal ε²)`. -/
theorem enorm_le_of_tailBound {n k : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUN : closure U ⊆ endStrip N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : PlaneCoord → Fin n → ℝ} {ε : ℝ}, 0 < ε →
      FloerTailBound k δ N f (ENNReal.ofReal (ε ^ 2)) →
      ∀ i : Fin n, chartSobolevENorm U k 2 (fun y => f y i) ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨B, hB⟩ := hUc.isBounded.subset_closedBall (0 : PlaneCoord)
  obtain ⟨M, hM⟩ := exists_nat_ge (max B 1)
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hUU : U ⊆ endStrip N := subset_closure.trans hUN
  have hcov : U ⊆ ⋃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N := by
    intro y hy
    have hyB : ‖y‖ ≤ B := mem_closedBall_zero_iff.1 (hB (subset_closure hy))
    have hy0 : |y 0| ≤ B := by
      have := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y
      simpa [EuclideanSpace.inner_single_left] using this.trans (by simpa using hyB)
    have hyN : N ≤ y 1 := (hUU hy).le
    set m : ℤ := ⌊y 0⌋
    have hm_le : (m : ℝ) ≤ y 0 := Int.floor_le (y 0)
    have hm_lt : y 0 < (m : ℝ) + 1 := Int.lt_floor_add_one (y 0)
    have hm_mem : m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Icc]
      have hB_le : B ≤ (M : ℝ) := (le_max_left B 1).trans hM
      have h1 : -(M : ℝ) ≤ y 0 := by linarith [(abs_le.1 hy0).1]
      have h2 : y 0 ≤ (M : ℝ) := by linarith [(abs_le.1 hy0).2]
      exact ⟨by exact_mod_cast (Int.le_floor.2 (by exact_mod_cast h1)),
        by exact_mod_cast (Int.floor_le_iff.2 (by push_cast; linarith))⟩
    refine Set.mem_iUnion₂.2 ⟨m, hm_mem, y + (-(m : ℝ)) • planeDir 0, ?_, by simp [add_assoc, ← add_smul]⟩
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (y + (-(m : ℝ)) • planeDir 0) 0; simp [planeDir]; linarith
    · show (y + (-(m : ℝ)) • planeDir 0) 0 < 1; simp [planeDir]; linarith
    · show N ≤ (y + (-(m : ℝ)) • planeDir 0) 1; simp [planeDir]; exact hyN
  set cardM : ℕ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).card
  set C : ℝ := Real.sqrt (cardM : ℝ) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {f ε} hε hf i => ?_⟩
  obtain ⟨G, hG, hlt⟩ := hf
  have hper_sq : ∀ ab ∈ chartMultiIndices k, ∀ m : ℤ,
      ∫⁻ y in (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
        (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro ab hab m
    have hadd : (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N =
        (fun y : PlaneCoord => y + (-(m : ℝ)) • planeDir 0) ⁻¹' endPeriod N := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa [add_assoc, ← add_smul] using hx
      · intro hy; exact ⟨y + (-(m : ℝ)) • planeDir 0, hy, by simp [add_assoc, ← add_smul]⟩
    rw [hadd]
    have hmeasP : MeasurableSet (endPeriod N) :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet)
    have hshift : ∫⁻ y in (fun y : PlaneCoord => y + (-(m : ℝ)) • planeDir 0) ⁻¹' endPeriod N,
        (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
        ∫⁻ y in endPeriod N, (‖G i ab (y + (m : ℝ) • planeDir 0)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      have hmeas_pre : MeasurableSet ((fun y : PlaneCoord => y + (-(m : ℝ)) • planeDir 0) ⁻¹' endPeriod N) :=
        hmeasP.preimage (measurable_id.add_const _)
      have htr := lintegral_add_right_eq_self (μ := volume)
        (f := (endPeriod N).indicator fun y => (‖G i ab (y + (m : ℝ) • planeDir 0)‖₊ : ℝ≥0∞) ^ (2 : ℝ))
        ((-(m : ℝ)) • planeDir 0)
      rw [← lintegral_indicator hmeasP, ← lintegral_indicator hmeas_pre, ← htr]
      refine lintegral_congr fun y => ?_
      have hsub : y + (-(m : ℝ)) • planeDir 0 + (m : ℝ) • planeDir 0 = y := by simp [add_assoc, ← add_smul]
      simp only [Set.indicator, Set.mem_preimage, hsub]; rfl
    rw [hshift]
    have hper_m : ∀ y, G i ab (y + (m : ℝ) • planeDir 0) = G i ab y := fun y => by
      rw [Int.cast_smul_eq_zsmul ℝ m (planeDir 0)]
      exact (hG i ab hab).2.1.zsmul m y
    refine setLIntegral_mono' hmeasP fun y hy => ?_
    rw [hper_m y]
    rw [show (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((G i ab y) ^ 2) by
      rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; congr 1; simp [sq_abs]]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp1 : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
    nlinarith [sq_nonneg (G i ab y)]
  have hjet_le : ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        (cardM : ℝ≥0∞) * ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro ab hab
    have hfin_union : ∀ (S : Finset ℤ) (g : PlaneCoord → ℝ≥0∞),
        ∫⁻ y in ⋃ m ∈ S, (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N, g y ≤
          ∑ m ∈ S, ∫⁻ y in (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N, g y := by
      intro S g
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
    calc ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        ≤ ∫⁻ y in ⋃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
            (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_set hcov
      _ ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∫⁻ y in (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) '' endPeriod N,
              (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := hfin_union _ _
      _ ≤ ∑ _m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          Finset.sum_le_sum fun m _ => hper_sq ab hab m
      _ = (cardM : ℝ≥0∞) * ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          simp [cardM, Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
      ENNReal.ofReal (ε ^ 2) :=
    (Finset.single_le_sum
      (f := fun i' => ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hlt.le
  have hjet : HasChartWeakJet U k 2 (fun y => f y i) (G i) := by
    intro ab hab
    refine ⟨FloerEndMap.Tube.word_restrict hU hO hUU _ _ _ (hG i ab hab).1, ?_⟩
    refine FloerEndMap.Tube.memL2_of_sq
      ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hUU le_rfl)) ?_
    have hsq_eq : ∫⁻ y in U, ENNReal.ofReal ((G i ab y) ^ 2) =
        ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
      lintegral_congr fun y => by
        rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; congr 1; simp [sq_abs]
    rw [hsq_eq]
    exact lt_of_le_of_lt (hjet_le ab hab)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top cardM)
        (lt_of_le_of_lt (Finset.single_le_sum
          (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) hab) (lt_of_le_of_lt htot ENNReal.ofReal_lt_top)))
  have hpow : chartJetNormPow U k 2 (G i) ≤ ENNReal.ofReal ((C * ε) ^ 2) := by
    rw [FloerEndMap.Tube.jetPow_eq]
    have h1 : ∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G i ab y) ^ 2) =
        ∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      refine Finset.sum_congr rfl fun ab _ => lintegral_congr fun y => ?_
      rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; congr 1; simp [sq_abs]
    rw [h1]
    calc ∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, (‖G i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        ≤ ∑ ab ∈ chartMultiIndices k,
            (cardM : ℝ≥0∞) * ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          Finset.sum_le_sum hjet_le
      _ = (cardM : ℝ≥0∞) * ∑ ab ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (cardM : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) := mul_le_mul_left' htot _
      _ = ENNReal.ofReal ((cardM : ℝ) * ε ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((C * ε) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC2 : (cardM : ℝ) ≤ C ^ 2 := by
            dsimp [C]
            have hsr : Real.sqrt (cardM : ℝ) ^ 2 = (cardM : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
            nlinarith [Real.sqrt_nonneg (cardM : ℝ)]
          nlinarith [sq_nonneg ε]
  refine (FloerEndMap.Tube.enorm_le_jet hjet).trans ?_
  calc chartJetNormPow U k 2 (G i) ^ (1 / (2 : ℝ))
      ≤ ENNReal.ofReal ((C * ε) ^ 2) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hpow (by norm_num)
    _ = ENNReal.ofReal (C * ε) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (by positivity)]

/-- Uniform tube entry radius `L` and smallness `‖logAt‖ ≤ ρ b / 2` along a continuous stage loop. -/
theorem uniform_tube_of_loop {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (A : ∀ b : Bool, FloerTube (floerOrbitAt p q b))
    (ρ : Bool → ℝ) (hρ : ∀ b, 0 < ρ b) (S₀ : ℝ) :
    ∃ L : ℝ, max (S₀ + 2) 2 ≤ L ∧
      ∀ (b : Bool) (s : unitInterval),
        (γ s).map.inTube b (A b) (L - 1) ∧
        FloerTailBound k δ (L - 1) ((γ s).map.logAt b (A b)) ⊤ ∧
        (∀ y : PlaneCoord, L - 1 ≤ y 1 → ‖(γ s).map.logAt b (A b) y‖ ≤ ρ b / 2) := by
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  have hk4 : 4 ≤ k := by have := (γ 0).small.1; omega
  have hδ0 : 0 ≤ δ := (γ 0).small.2.1.le
  obtain ⟨C, hC_pos, hsup⟩ := tail_sup (k := k) hk4 hδ0
  have hloc : ∀ (b : Bool) (s₀ : unitInterval),
      ∃ (W : Set unitInterval) (N₀ : ℝ), IsOpen W ∧ s₀ ∈ W ∧ 0 ≤ N₀ ∧
        ∀ s ∈ W, (γ s).map.inTube b (A b) N₀ ∧
          FloerTailBound k δ N₀ ((γ s).map.logAt b (A b)) ⊤ ∧
          ∀ y : PlaneCoord, N₀ + 1 ≤ y 1 → ‖(γ s).map.logAt b (A b) y‖ ≤ ρ b / 2 := by
    intro b s₀
    let X₀ : FloerCylinderInput := ⟨T, p, q, (γ s₀).path, (γ s₀).map, k, δ, (γ s₀).small⟩
    obtain ⟨A₀, N_orig, hN_orig, hin_orig, htail_orig⟩ := (γ s₀).weighted.2 b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (FloerEndMap.eventually_inTube (γ s₀).map b (A b))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (FloerEndMap.Tube.logAt_small X₀ b (A b) (div_pos (hρ b) (by norm_num : (0 : ℝ) < 4)))
    set N₀ : ℝ := max (max N₁ N₂) 0
    have hN₀_nn : 0 ≤ N₀ := le_max_right _ _
    have hin₀ : (γ s₀).map.inTube b (A b) N₀ := hN₁ N₀ ((le_max_left _ _).trans (le_max_left _ _))
    have htail₀ : FloerTailBound k δ N₀ ((γ s₀).map.logAt b (A b)) ⊤ :=
      FloerEndMap.Tube.tail_transfer X₀ (γ s₀).weighted.1 b A₀ (A b) N_orig N₀ hN_orig hin_orig hin₀ htail_orig
    set ε : ℝ := ρ b / (4 * C)
    have hε : 0 < ε := div_pos (hρ b) (mul_pos (by norm_num) hC_pos)
    let S_bas : Set (FloerPair T p q) :=
      {z | z.2.inTube b (A b) N₀ ∧
        FloerTailBound k δ N₀ (fun y => z.2.logAt b (A b) y - (γ s₀).map.logAt b (A b) y)
          (ENNReal.ofReal (ε ^ 2))}
    have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 S_bas :=
      FloerBasic.tail (γ s₀).map (γ s₀).weighted b (A b) (Set.mem_univ _) N₀ hN₀_nn ⟨hin₀, htail₀⟩ ε hε
    let W : Set unitInterval := γ ⁻¹' (FloerStage.view ⁻¹' S_bas)
    have hW_open : IsOpen W :=
      (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hγ)
    have hs₀W : s₀ ∈ W := by
      refine ⟨hin₀, ?_⟩
      have h0 : (fun y => (γ s₀).map.logAt b (A b) y - (γ s₀).map.logAt b (A b) y) =
          fun _ (_ : Fin (A b).n) => (0 : ℝ) := by funext y i; simp
      rw [FloerStage.view, h0]
      exact FloerEndMap.Topo.tail_zero k δ N₀ (A b).n (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε))
    refine ⟨W, N₀, hW_open, hs₀W, hN₀_nn, fun s hsW => ?_⟩
    obtain ⟨hins, hdiffs⟩ := hsW
    let Xs : FloerCylinderInput := ⟨T, p, q, (γ s).path, (γ s).map, k, δ, (γ s).small⟩
    obtain ⟨As, Ns, hNs, hins_orig, htails_orig⟩ := (γ s).weighted.2 b
    have htails : FloerTailBound k δ N₀ ((γ s).map.logAt b (A b)) ⊤ :=
      FloerEndMap.Tube.tail_transfer Xs (γ s).weighted.1 b As (A b) Ns N₀ hNs hins_orig hins htails_orig
    refine ⟨hins, htails, fun y hy => ?_⟩
    have hcont_log : ∀ u : FloerCylinderMap T p q, u.inTube b (A b) N₀ →
        ContinuousOn (u.logAt b (A b)) (endStrip N₀) := fun u hu =>
      (A b).smoothLog.continuousOn.comp
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (FloerEndMap.Tube.outward_cont u b)).continuousOn
        fun z hz => hu z hz.le
    have hfc : ContinuousOn (fun z => (γ s).map.logAt b (A b) z - (γ s₀).map.logAt b (A b) z) (endStrip N₀) :=
      (hcont_log _ hins).sub (hcont_log _ hin₀)
    have hfp : ∀ i, Function.Periodic
        (fun z => ((γ s).map.logAt b (A b) z - (γ s₀).map.logAt b (A b) z) i) (planeDir 0) :=
      fun i z => congrArg₂ (· - ·) (FloerEndMap.Tube.logAt_periodic Xs b (A b) i z)
        (FloerEndMap.Tube.logAt_periodic X₀ b (A b) i z)
    have hbnd := hsup (A b).n N₀ hN₀_nn _ hfc hfp ε hε hdiffs y hy
    have hfn : ‖(γ s).map.logAt b (A b) y - (γ s₀).map.logAt b (A b) y‖ ≤ C * ε :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [Real.norm_eq_abs]; exact hbnd i
    have hCε : C * ε = ρ b / 4 := by dsimp [ε]; field_simp [hC_pos.ne']; ring
    have hsm₀ : ‖(γ s₀).map.logAt b (A b) y‖ < ρ b / 4 :=
      hN₂ N₀ ((le_max_right _ _).trans (le_max_left _ _)) y (by linarith)
    have htri := norm_le_norm_add_norm_sub' ((γ s).map.logAt b (A b) y) ((γ s₀).map.logAt b (A b) y)
    linarith
  have hcov_b : ∀ b : Bool, ∃ L_b : ℝ, 1 ≤ L_b ∧ ∀ s : unitInterval,
      (γ s).map.inTube b (A b) (L_b - 1) ∧
      FloerTailBound k δ (L_b - 1) ((γ s).map.logAt b (A b)) ⊤ ∧
      ∀ y : PlaneCoord, L_b - 1 ≤ y 1 → ‖(γ s).map.logAt b (A b) y‖ ≤ ρ b / 2 := by
    intro b
    choose W N₀ hW_open hsW hN₀_nn hW_prop using hloc b
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W hW_open fun s _ => mem_iUnion.2 ⟨s, hsW s⟩
    let L_b : ℝ := max 1 (F.sup' (by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have := hF (mem_univ (0 : unitInterval)); simp [hne] at this) (fun s => N₀ s + 2))
    refine ⟨L_b, le_max_left _ _, fun s => ?_⟩
    obtain ⟨s₀, hs₀F, hsW'⟩ := mem_iUnion₂.1 (hF (mem_univ s))
    have hNle : N₀ s₀ + 1 ≤ L_b - 1 := by
      have hle : N₀ s₀ + 2 ≤ L_b := (Finset.le_sup' (fun t => N₀ t + 2) hs₀F).trans (le_max_right _ _)
      linarith
    obtain ⟨hin, htail, hsm⟩ := hW_prop s₀ s hsW'
    exact ⟨fun y hy => hin y (by linarith), floerTailBound_mono_N (by linarith) htail,
      fun y hy => hsm y (by linarith)⟩
  obtain ⟨L_t, hLt1, hLt⟩ := hcov_b true
  obtain ⟨L_f, hLf1, hLf⟩ := hcov_b false
  set L : ℝ := max (max (S₀ + 2) 2) (max L_t L_f)
  refine ⟨L, le_max_left _ _, fun b s => ?_⟩
  cases b with
  | true =>
    have hle : L_t ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hin, htail, hsm⟩ := hLt s
    exact ⟨fun y hy => hin y (by linarith), floerTailBound_mono_N (by linarith) htail,
      fun y hy => hsm y (by linarith)⟩
  | false =>
    have hle : L_f ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨hin, htail, hsm⟩ := hLf s
    exact ⟨fun y hy => hin y (by linarith), floerTailBound_mono_N (by linarith) htail,
      fun y hy => hsm y (by linarith)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
