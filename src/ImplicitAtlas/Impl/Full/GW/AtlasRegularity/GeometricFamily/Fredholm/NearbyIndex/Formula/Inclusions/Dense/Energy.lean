import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Cutoff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeightedBounds

/-! The weighted target norm of a cut form: compact disks and smoothed necks are
unchanged, and on the nodal ends the tail tends to zero. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense

set_option maxHeartbeats 1200000

section Jets

variable {ι : Type} [Fintype ι]

lemma frameNormSq_zero' : frameNormSq (0 : ι → ℝ) = 0 := by
  simp [frameNormSq]

lemma hasCovJet_zero (U : Set PlaneCoord) (k : ℕ) :
    HasCovJet U 0 k (fun _ => (0 : ι → ℝ)) (fun _ _ => 0) := by
  intro w hw
  clear hw
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons d w ih =>
    exact ⟨fun _ => 0, ih, Fibres.Return.chartWeakCovDeriv_zero_iff.mpr
      (fun _ => Fibres.Return.chartWeakDeriv_zero _)⟩

lemma pieceJets_zero_fun (y : PlaneCoord) (j : ℕ) :
    pieceJets (0 : ι → ℝ) (fun _ => 0) (fun _ _ => 0) y j = 0 := by
  cases j <;> simp [pieceJets, frameNormSq, covTensorNormSq]

lemma compactSq_zero (k : ℕ) : CompactSq k (fun _ => (0 : ι → ℝ)) 0 := by
  refine ⟨continuousOn_const, fun _ _ => 0, hasCovJet_zero _ k, ?_, ?_⟩
  · unfold weightedFinite
    simp [pieceJets_zero_fun]
  · unfold weightedIntegral
    simp [pieceJets_zero_fun]

lemma hasPieceNormSq_zero (r : CylinderRegion) (k : ℕ) (δ : ℝ) :
    HasPieceNormSq r 0 k δ (0 : ι → ℝ) (fun _ => 0) 0 := by
  refine ⟨fun _ _ => 0, hasCovJet_zero _ k, ?_, ?_⟩
  · unfold weightedFinite
    simp [pieceJets_zero_fun]
  · unfold weightedIntegral
    simp [pieceJets_zero_fun, frameNormSq_zero']

lemma hasPieceNormSq_congr {r : CylinderRegion} {k : ℕ} {δ : ℝ} {c : ι → ℝ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {s : ℝ} (heq : ∀ y ∈ r.strip, f₁ y = f₂ y)
    (h : HasPieceNormSq r 0 k δ c f₁ s) : HasPieceNormSq r 0 k δ c f₂ s := by
  rcases h with ⟨G, hG, hfin, hs⟩
  have hae : f₁ =ᵐ[volume.restrict r.strip] f₂ := by
    filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy using heq y hy
  have hG2 : HasCovJet r.strip 0 k f₂ G := fun w hw =>
    Fibres.Insert.chartWeakCovWord_zero_congr_left hae (hG w hw)
  have hper : ∀ᵐ y ∂(volume.restrict r.period), f₁ y = f₂ y :=
    Fibres.Insert.ae_restrict_period_of_ae_restrict_strip hae
  have hjets : ∀ᵐ y ∂(volume.restrict r.period),
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₁ G y l) ^ 2) *
        Real.exp (2 * δ * r.distance y) =
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₂ G y l) ^ 2) *
        Real.exp (2 * δ * r.distance y) := by
    filter_upwards [hper] with y hy
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero => simp [pieceJets, hy]
    | succ l => rfl
  refine ⟨G, hG2, hfin.congr hjets, ?_⟩
  rw [hs]
  congr 1
  unfold weightedIntegral
  exact integral_congr_ae hjets

/-! ### The cylindrical end -/

abbrev endRegion : CylinderRegion := CylinderRegion.positive 0

lemma iterDir_cut (c0 c1 R : ℝ) (w : List (Fin 2)) (y : PlaneCoord) :
    Fibres.Return.iterDir w (fun y => c0 + c1 * step (y 1 - R)) y =
      (if w = [] then c0 else 0) +
        c1 * (w.map fun d => planeDir d 1).prod * deriv^[w.length] step (y 1 - R) := by
  induction w generalizing y with
  | nil => simp [Fibres.Return.iterDir]
  | cons d w ih =>
    have hfun : Fibres.Return.iterDir w (fun y => c0 + c1 * step (y 1 - R)) =
        fun y : PlaneCoord => (if w = [] then c0 else 0) +
          c1 * (w.map fun d => planeDir d 1).prod * deriv^[w.length] step (y 1 - R) :=
      funext ih
    have h1 : HasDerivAt (deriv^[w.length] step) (deriv^[w.length + 1] step (y 1 - R))
        (y 1 - R) := by
      have hd : Differentiable ℝ (deriv^[w.length] step) :=
        (step_deriv_contDiff _).differentiable (by exact_mod_cast le_top)
      rw [Function.iterate_succ_apply']
      exact (hd _).hasDerivAt
    have h2 : HasFDerivAt (fun y : PlaneCoord => y 1 - R)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const R
    have h3 := h1.comp_hasFDerivAt y h2
    have h4 := (h3.const_mul (c1 * (w.map fun d => planeDir d 1).prod)).const_add
      (if w = [] then c0 else 0)
    change fderiv ℝ (Fibres.Return.iterDir w (fun y => c0 + c1 * step (y 1 - R))) y
      (planeDir d) = _
    rw [hfun]
    have h5 := h4.fderiv
    simp only [Function.comp_def] at h5
    rw [h5]
    simp only [List.cons_ne_nil, if_false, zero_add, List.map_cons, List.prod_cons,
      List.length_cons, ContinuousLinearMap.smul_apply, smul_eq_mul]
    change c1 * (w.map fun d => planeDir d 1).prod *
      (deriv^[w.length + 1] step (y 1 - R) * planeDir d 1) = _
    ring

lemma abs_prod_planeDir (w : List (Fin 2)) : |(w.map fun d => planeDir d 1).prod| ≤ 1 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    have hd : |planeDir d 1| ≤ 1 := by
      unfold planeDir
      rw [EuclideanSpace.single_apply]
      split_ifs <;> simp
    exact mul_le_one₀ hd (abs_nonneg _) ih

lemma abs_iterDir_cut {k : ℕ} {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hM : ∀ n ≤ k, ∀ x, |deriv^[n] step x| ≤ M0) (c0 c1 R : ℝ) (w : List (Fin 2))
    (hw : w.length ≤ k) (y : PlaneCoord) :
    |Fibres.Return.iterDir w (fun y => c0 + c1 * step (y 1 - R)) y| ≤ |c0| + |c1| * M0 := by
  rw [iterDir_cut]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact le_rfl
    · simp
  · rw [abs_mul, abs_mul]
    have h1 := abs_prod_planeDir w
    have h2 := hM w.length hw (y 1 - R)
    calc |c1| * |(w.map fun d => planeDir d 1).prod| * |deriv^[w.length] step (y 1 - R)|
        ≤ |c1| * 1 * M0 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
            (by positivity)
      _ = |c1| * M0 := by ring

/-- The diagonal matrix of the cut-off `c0 + c1 * step (s - R)`. -/
def cutMat [DecidableEq ι] (c0 c1 R : ℝ) (y : PlaneCoord) (a b : ι) : ℝ :=
  (if a = b then c0 else 0) + (if a = b then c1 else 0) * step (y 1 - R)

lemma cutMat_smooth [DecidableEq ι] (c0 c1 R : ℝ) (a b : ι) (U : Set PlaneCoord) :
    ContDiffOn ℝ ∞ (fun y => cutMat c0 c1 R y a b) U := by
  unfold cutMat
  have h : ContDiff ℝ ∞ (fun y : PlaneCoord => step (y 1 - R)) :=
    step_contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)
  exact (contDiff_const.add (contDiff_const.mul h)).contDiffOn

lemma cutMat_sum [DecidableEq ι] (c0 c1 R : ℝ) (f : PlaneCoord → ι → ℝ) :
    (fun x a => ∑ b : ι, cutMat c0 c1 R x a b * f x b) =
      fun x => (c0 + c1 * step (x 1 - R)) • f x := by
  funext x a
  have h : ∀ b : ι, cutMat c0 c1 R x a b * f x b =
      if a = b then (c0 + c1 * step (x 1 - R)) * f x b else 0 := by
    intro b
    unfold cutMat
    split_ifs <;> ring
  simp [h]

lemma endDist_continuous : Continuous endRegion.distance := by
  change Continuous fun x : PlaneCoord => x 1 - 0
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const

lemma restrict_period_eq (r : CylinderRegion) :
    volume.restrict r.period = volume.restrict (r.period ∩ r.strip) := by
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null ?_ (Fibres.Insert.volume_period_diff_strip r)
    rintro x ⟨hp, hn⟩
    exact ⟨hp, fun hs => hn ⟨hp, hs⟩⟩
  · simp [Set.diff_eq_empty.mpr (Set.inter_subset_left (s := r.period) (t := r.strip))]

lemma endCore_measurable : MeasurableSet (endRegion.period ∩ endRegion.strip) := by
  have m0 : Measurable fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have m1 : Measurable fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hP : MeasurableSet endRegion.period := by
    have h : MeasurableSet ({y : PlaneCoord | 0 ≤ y 0} ∩
        ({y : PlaneCoord | y 0 < 1} ∩ {y : PlaneCoord | 0 ≤ y 1})) :=
      (measurableSet_le measurable_const m0).inter
        ((measurableSet_lt m0 measurable_const).inter (measurableSet_le measurable_const m1))
    exact h
  exact hP.inter endRegion.isOpen_strip.measurableSet

variable [DecidableEq ι] {k : ℕ} {δ : ℝ} {f : PlaneCoord → ι → ℝ}
  {J : List (Fin 2) → PlaneCoord → ι → ℝ}

/-- The weighted bound for the cut field on a measurable subset of the end. -/
lemma cut_bound (hf : ContinuousOn f endRegion.strip) (hJ : HasCovJet endRegion.strip 0 k f J)
    {M0 : ℝ} (hM0 : 0 ≤ M0) (hM : ∀ n ≤ k, ∀ x, |deriv^[n] step x| ≤ M0) (c0 c1 R : ℝ)
    {T : Set PlaneCoord} (hT : MeasurableSet T) (hTU : T ⊆ endRegion.strip) {r : ℝ}
    (hr : HasWeightedNormSq (volume.restrict T) k δ endRegion.distance 0 (pieceJets 0 f J) r) :
    ∃ r', HasWeightedNormSq (volume.restrict T) k δ endRegion.distance 0
      (pieceJets 0 (fun x => (c0 + c1 * step (x 1 - R)) • f x)
        (Fibres.Return.matJet (cutMat c0 c1 R) J)) r' ∧
      r' ≤ Fibres.Return.matMulConst (Fintype.card ι) k (|c0| + |c1| * M0) * r := by
  have h := Fibres.Return.hasWeightedNormSq_mat_mul (U := endRegion.strip)
    endRegion.isOpen_strip (k := k) (M := cutMat c0 c1 R)
    (fun a b => cutMat_smooth c0 c1 R a b _) hf hJ hTU hT
    (B := |c0| + |c1| * M0) (by positivity)
    (fun a b w hw x _ => by
      have h := abs_iterDir_cut hM0 hM (if a = b then c0 else 0) (if a = b then c1 else 0) R w hw x
      refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hM0))
      · split_ifs
        · exact le_rfl
        · simp
      · split_ifs
        · exact le_rfl
        · simp)
    endDist_continuous hr
  rwa [cutMat_sum] at h

lemma cut_jet (hJ : HasCovJet endRegion.strip 0 k f J) (c0 c1 R : ℝ) :
    HasCovJet endRegion.strip 0 k (fun x => (c0 + c1 * step (x 1 - R)) • f x)
      (Fibres.Return.matJet (cutMat c0 c1 R) J) := by
  have h := Fibres.Return.hasCovJet_mat_mul (U := endRegion.strip) endRegion.isOpen_strip
    (M := cutMat c0 c1 R) (fun a b => cutMat_smooth c0 c1 R a b _) hJ
  rwa [cutMat_sum] at h

lemma hasPieceNormSq_cut (hf : ContinuousOn f endRegion.strip) {s : ℝ}
    (h : HasPieceNormSq endRegion 0 k δ 0 f s) (c0 c1 R : ℝ) :
    ∃ t, HasPieceNormSq endRegion 0 k δ 0
      (fun x => (c0 + c1 * step (x 1 - R)) • f x) t := by
  obtain ⟨J, hJ, hn⟩ := h
  rw [frameNormSq_zero', restrict_period_eq] at hn
  obtain ⟨M0, hM0, hM⟩ := step_bound k
  obtain ⟨t, ht, _⟩ := cut_bound hf hJ hM0 hM c0 c1 R endCore_measurable inter_subset_right hn
  refine ⟨t, _, cut_jet hJ c0 c1 R, ?_⟩
  rw [frameNormSq_zero', restrict_period_eq]
  exact ht

lemma iterDir_tail (R : ℝ) (a b : ι) (w : List (Fin 2)) {x : PlaneCoord} (hx : x 1 < R - 1) :
    Fibres.Return.iterDir w (fun y => cutMat 1 (-1) R y a b) x = 0 := by
  have h := iterDir_cut (if a = b then (1 : ℝ) else 0) (if a = b then (-1 : ℝ) else 0) R w x
  refine h.trans ?_
  have hx' : x 1 - R < -1 := by linarith
  cases w with
  | nil =>
    simp only [if_true, List.map_nil, List.prod_nil, mul_one, List.length_nil,
      Function.iterate_zero, id_eq, step_one hx'.le]
    split_ifs <;> ring
  | cons d w =>
    rw [List.length_cons, step_deriv_zero_left w.length hx']
    simp

/-- Outside the transition region the cut-away part and its jets vanish. -/
lemma tail_integrand_zero (R : ℝ) {x : PlaneCoord} (hx : x 1 < R - 1) :
    weightedIntegrand k δ endRegion.distance
      (pieceJets 0 (fun x => (1 + -1 * step (x 1 - R)) • f x)
        (Fibres.Return.matJet (cutMat 1 (-1) R) J)) x = 0 := by
  have hJ0 : Fibres.Return.matJet (cutMat 1 (-1) R) J = fun w y a =>
      ∑ b : ι, ((Fibres.Return.leibnizTerms w).map (fun p =>
        Fibres.Return.iterDir p.1 (fun z => cutMat 1 (-1) R z a b) y * J p.2 y b)).sum := rfl
  have hz : ∀ w : List (Fin 2), Fibres.Return.matJet (cutMat 1 (-1) R) J w x = 0 := by
    intro w
    funext a
    rw [hJ0]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    rw [iterDir_tail R a b p.1 hx, zero_mul]
  have h0 : (1 + -1 * step (x 1 - R)) • f x = 0 := by
    rw [step_one (by linarith : x 1 - R ≤ -1)]
    simp
  have hj : ∀ j, pieceJets 0 (fun x => (1 + -1 * step (x 1 - R)) • f x)
      (Fibres.Return.matJet (cutMat 1 (-1) R) J) x j = 0 := by
    intro j
    cases j with
    | zero =>
      change Real.sqrt (frameNormSq ((1 + -1 * step (x 1 - R)) • f x - 0)) = 0
      rw [h0, sub_zero, frameNormSq_zero', Real.sqrt_zero]
    | succ j =>
      change Real.sqrt (covTensorNormSq (Fibres.Return.matJet (cutMat 1 (-1) R) J) (j + 1) x) = 0
      have hc : covTensorNormSq (Fibres.Return.matJet (cutMat 1 (-1) R) J) (j + 1) x = 0 := by
        unfold covTensorNormSq
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hz, frameNormSq_zero']
      rw [hc, Real.sqrt_zero]
  have hs : (∑ j ∈ Finset.range (k + 1), (pieceJets 0 (fun x => (1 + -1 * step (x 1 - R)) • f x)
      (Fibres.Return.matJet (cutMat 1 (-1) R) J) x j) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hj]; ring
  unfold weightedIntegrand
  rw [hs, zero_mul]

/-- The weighted norm of the cut-away part tends to zero. -/
lemma tail_small (hf : ContinuousOn f endRegion.strip) {s : ℝ}
    (h : HasPieceNormSq endRegion 0 k δ 0 f s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ t < ε, HasPieceNormSq endRegion 0 k δ 0
      (fun x => (1 + -1 * step (x 1 - R)) • f x) t := by
  obtain ⟨J, hJ, hn⟩ := h
  rw [frameNormSq_zero', restrict_period_eq] at hn
  obtain ⟨M0, hM0, hM⟩ := step_bound k
  set P : Set PlaneCoord := endRegion.period ∩ endRegion.strip with hPdef
  have hPm : MeasurableSet P := endCore_measurable
  have hPU : P ⊆ endRegion.strip := inter_subset_right
  set N : PlaneCoord → ℝ := weightedIntegrand k δ endRegion.distance (pieceJets 0 f J)
    with hNdef
  have hNint : Integrable N (volume.restrict P) := hn.1
  have hN0 : ∀ x, 0 ≤ N x := fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  set H : ℝ → Set PlaneCoord := fun R => {x | R - 2 < x 1} with hHdef
  have hHm : ∀ R, MeasurableSet (H R) := fun R =>
    measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have htail : Tendsto (fun R => ∫ x in P, (H R).indicator N x) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict P)
      (l := (atTop : Filter ℝ)) (F := fun R x => (H R).indicator N x) (f := fun _ => (0 : ℝ)) N
      (Eventually.of_forall fun R => hNint.aestronglyMeasurable.indicator (hHm R))
      (Eventually.of_forall fun R => Eventually.of_forall fun x => by
        refine (norm_indicator_le_norm_self N x).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hN0 x)])
      hNint
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (x 1 + 2)] with R hR
        rw [Set.indicator_of_not_mem]
        simp only [hHdef, mem_setOf_eq, not_lt]
        linarith)
    simpa using h
  set K : ℝ := Fibres.Return.matMulConst (Fintype.card ι) k (|(1 : ℝ)| + |(-1 : ℝ)| * M0)
    with hKdef
  have hKt : Tendsto (fun R => K * ∫ x in P, (H R).indicator N x) atTop (𝓝 0) := by
    simpa using htail.const_mul K
  filter_upwards [hKt.eventually_lt_const hε] with R hR
  obtain ⟨t, ht, _⟩ := cut_bound hf hJ hM0 hM 1 (-1) R hPm hPU hn
  set T : Set PlaneCoord := P ∩ H R with hTdef
  have hTm : MeasurableSet T := hPm.inter (hHm R)
  have hTP : T ⊆ P := inter_subset_left
  have hTn : HasWeightedNormSq (volume.restrict T) k δ endRegion.distance 0 (pieceJets 0 f J)
      (∫ x in T, N x) := by
    refine ⟨hNint.mono_measure (Measure.restrict_mono hTP le_rfl), ?_⟩
    rw [zero_add]
    rfl
  obtain ⟨t', ht', hle⟩ := cut_bound hf hJ hM0 hM 1 (-1) R hTm (hTP.trans hPU) hTn
  have htt : t = t' := by
    have e1 := ht.2
    have e2 := ht'.2
    rw [zero_add] at e1 e2
    rw [e1, e2]
    change (∫ x in P, weightedIntegrand k δ endRegion.distance
        (pieceJets 0 (fun x => (1 + -1 * step (x 1 - R)) • f x)
          (Fibres.Return.matJet (cutMat 1 (-1) R) J)) x) =
      ∫ x in T, weightedIntegrand k δ endRegion.distance
        (pieceJets 0 (fun x => (1 + -1 * step (x 1 - R)) • f x)
          (Fibres.Return.matJet (cutMat 1 (-1) R) J)) x
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hPm hTP fun x hx => ?_
    have hx1 : x 1 ≤ R - 2 := le_of_not_lt fun h => hx.2 ⟨hx.1, h⟩
    exact tail_integrand_zero R (by linarith)
  refine ⟨t, ?_, _, cut_jet hJ 1 (-1) R, ?_⟩
  · rw [htt]
    refine hle.trans_lt ?_
    rw [← setIntegral_indicator (hHm R)] at *
    exact hR
  · rw [frameNormSq_zero', restrict_period_eq]
    exact ht

end Jets

/-! ### Necks and ends of the fibre -/

section Neck

variable {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ}

/-- The conditions on one piece of `CylSq` with vanishing limit. -/
def Piece (a : ℂ) (kind : PieceKind) (f : PlaneCoord → ι → ℝ) (s : ℝ) : Prop :=
  ContinuousOn f {y | valid a (y 1)} ∧ IsPeriodicIn kind.region f ∧
    HasPieceNormSq kind.region 0 k δ 0 f s

lemma cylSq_false_zero {f : Bool → PlaneCoord → ι → ℝ} {r : ℝ} :
    CylSq false k δ 0 f 0 r ↔ ∃ x y, Piece (k := k) (δ := δ) 0 .bubbleEnd (f true) x ∧
      Piece (k := k) (δ := δ) 0 .bubbleEnd (f false) y ∧ r = x + y := by
  unfold CylSq Piece
  simp only [if_true, Bool.false_eq_true, if_false, true_and]

lemma cylSq_false_ne {a : ℂ} (ha : a ≠ 0) {f : Bool → PlaneCoord → ι → ℝ} {r : ℝ} :
    CylSq false k δ a f 0 r ↔ Piece (k := k) (δ := δ) a (.bubbleNeck (length a)) (f true) r := by
  unfold CylSq Piece
  simp only [if_neg ha, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨c, h1, h2, rfl, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨0, h1, h2, rfl, h3⟩

lemma valid_sub_wide {a : ℂ} {y : PlaneCoord} (h : valid a (y 1)) : y ∈ wide a := by
  refine ⟨by linarith [h.1], ?_⟩
  rcases h.2 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

lemma piece_zero (a : ℂ) (kind : PieceKind) {f : PlaneCoord → ι → ℝ}
    (hstrip : ∀ y ∈ kind.region.strip, y ∈ wide a) (hf : ∀ y ∈ wide a, f y = 0)
    (hper : ∀ y ∈ kind.region.strip, y + planeDir 0 ∈ wide a) :
    Piece (k := k) (δ := δ) a kind f 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.congr fun y hy => hf y (valid_sub_wide hy)
  · filter_upwards [ae_restrict_mem kind.region.isOpen_strip.measurableSet] with y hy
    rw [hf y (hstrip y hy), hf _ (hper y hy)]
  · exact hasPieceNormSq_congr (fun y hy => (hf y (hstrip y hy)).symm)
      (hasPieceNormSq_zero _ _ _)

lemma piece_congr {a : ℂ} {kind : PieceKind} {f f' : PlaneCoord → ι → ℝ} {s : ℝ}
    (hstrip : ∀ y ∈ kind.region.strip, y ∈ wide a) (hf : ∀ y ∈ wide a, f y = f' y)
    (hper : ∀ y ∈ kind.region.strip, y + planeDir 0 ∈ wide a)
    (h : Piece (k := k) (δ := δ) a kind f s) : Piece (k := k) (δ := δ) a kind f' s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.congr fun y hy => (hf y (valid_sub_wide hy)).symm, ?_, ?_⟩
  · filter_upwards [h2, ae_restrict_mem kind.region.isOpen_strip.measurableSet] with y hy hm
    rw [← hf _ (hper y hm), ← hf y (hstrip y hm), hy]
  · exact hasPieceNormSq_congr (fun y hy => hf y (hstrip y hy)) h3

lemma planeDir_zero_one : planeDir (0 : Fin 2) (1 : Fin 2) = 0 := by
  unfold planeDir
  rw [EuclideanSpace.single_apply, if_neg (by decide)]

lemma shift_one (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  change y 1 + planeDir (0 : Fin 2) (1 : Fin 2) = y 1
  rw [planeDir_zero_one, add_zero]

lemma end_strip_wide : ∀ y ∈ endRegion.strip, y ∈ wide 0 := by
  intro y hy
  have h : 0 < y 1 := hy
  exact ⟨by linarith, Or.inl rfl⟩

lemma end_shift_wide : ∀ y ∈ endRegion.strip, y + planeDir 0 ∈ wide 0 := by
  intro y hy
  have h : 0 < y 1 := hy
  exact ⟨by rw [shift_one]; linarith, Or.inl rfl⟩

lemma neck_strip_wide {a : ℂ} :
    ∀ y ∈ (PieceKind.bubbleNeck (length a)).region.strip, y ∈ wide a := by
  intro y hy
  have h : 0 < y 1 ∧ y 1 < 6 * length a := hy
  exact ⟨by linarith [h.1], Or.inr (by linarith [h.2])⟩

lemma neck_shift_wide {a : ℂ} :
    ∀ y ∈ (PieceKind.bubbleNeck (length a)).region.strip, y + planeDir 0 ∈ wide a := by
  intro y hy
  have h : 0 < y 1 ∧ y 1 < 6 * length a := hy
  exact ⟨by rw [shift_one]; linarith [h.1], Or.inr (by rw [shift_one]; linarith [h.2])⟩

lemma piece_end_cut {f : PlaneCoord → ι → ℝ} {s : ℝ} (h : Piece (k := k) (δ := δ) 0 .bubbleEnd f s)
    (c0 c1 R : ℝ) {f' : PlaneCoord → ι → ℝ} {t : ℝ}
    (hf : ∀ y ∈ wide 0, f' y = (c0 + c1 * step (y 1 - R)) • f y)
    (ht : HasPieceNormSq endRegion 0 k δ 0 (fun y => (c0 + c1 * step (y 1 - R)) • f y) t) :
    Piece (k := k) (δ := δ) 0 .bubbleEnd f' t := by
  have hstep : Continuous fun y : PlaneCoord => c0 + c1 * step (y 1 - R) :=
    continuous_const.add (continuous_const.mul (step_contDiff.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const)))
  refine piece_congr end_strip_wide (fun y hy => (hf y hy).symm) end_shift_wide
    (f := fun y => (c0 + c1 * step (y 1 - R)) • f y) ⟨hstep.continuousOn.smul h.1, ?_, ht⟩
  filter_upwards [h.2.1] with y hy
  rw [shift_one, hy]

lemma end_strip_valid : endRegion.strip ⊆ {y : PlaneCoord | valid 0 (y 1)} := by
  intro y hy
  have h : 0 < y 1 := hy
  exact ⟨h.le, Or.inl rfl⟩

end Neck

/-! ### The target norm -/

variable {I : Context} {g : G I} {p : g.D.P}

/-- Both the cut form and the cut-away part of one node, for all large `R`. -/
lemma neck_eventually (hg : g.Good) (hp : p ∈ g.D.Ω) {h : g.Form p} (j : Fin g.D.N) {r : ℝ}
    (hj : CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p h j) 0 r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      (∃ r', CylSq false (g.D.k - 1) g.D.δ (p.1 j)
        (g.neckForm p (mulForm (cut R) h) j) 0 r') ∧
      ∃ s < ε, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
        (g.neckForm p (mulForm (fun q => 1 - cut R q) h) j) 0 s := by
  classical
  by_cases ha : p.1 j = 0
  · rw [ha] at hj ⊢
    obtain ⟨x, y, hx, hy, _⟩ := cylSq_false_zero.mp hj
    have hb : ∀ b : Bool, ∃ s, Piece (k := g.D.k - 1) (δ := g.D.δ) 0 .bubbleEnd
        (g.neckForm p h j b) s := by
      intro b
      cases b
      · exact ⟨y, hy⟩
      · exact ⟨x, hx⟩
    choose s hs using hb
    have hcont : ∀ b, ContinuousOn (g.neckForm p h j b) endRegion.strip :=
      fun b => (hs b).1.mono end_strip_valid
    have hsmall : ∀ᶠ R : ℝ in atTop, ∀ b : Bool, ∃ t < ε / 2,
        HasPieceNormSq endRegion 0 (g.D.k - 1) g.D.δ 0
          (fun z => (1 + -1 * step (z 1 - R)) • g.neckForm p h j b z) t :=
      eventually_all.mpr fun b => tail_small (hcont b) (hs b).2.2 (half_pos hε)
    filter_upwards [hsmall] with R hR
    have hkeep : ∀ b z, z ∈ wide 0 → g.neckForm p (mulForm (cut R) h) j b z =
        (0 + 1 * step (z 1 - R)) • g.neckForm p h j b z := by
      intro b z hz
      rw [neckForm_mulForm, cut_end hg hp ha b hz, zero_add, one_mul]
    have haway : ∀ b z, z ∈ wide 0 → g.neckForm p (mulForm (fun q => 1 - cut R q) h) j b z =
        (1 + -1 * step (z 1 - R)) • g.neckForm p h j b z := by
      intro b z hz
      rw [neckForm_mulForm, cut_end hg hp ha b hz, neg_one_mul, ← sub_eq_add_neg]
    have hk : ∀ b : Bool, ∃ t, Piece (k := g.D.k - 1) (δ := g.D.δ) 0 .bubbleEnd
        (g.neckForm p (mulForm (cut R) h) j b) t := by
      intro b
      obtain ⟨t, ht⟩ := hasPieceNormSq_cut (hcont b) (hs b).2.2 0 1 R
      exact ⟨t, piece_end_cut (hs b) 0 1 R (hkeep b) ht⟩
    choose t ht using hk
    choose u hu hu' using hR
    refine ⟨⟨t true + t false, cylSq_false_zero.mpr ⟨_, _, ht true, ht false, rfl⟩⟩,
      u true + u false, by linarith [hu true, hu false], ?_⟩
    exact cylSq_false_zero.mpr ⟨_, _,
      piece_end_cut (hs true) 1 (-1) R (haway true) (hu' true),
      piece_end_cut (hs false) 1 (-1) R (haway false) (hu' false), rfl⟩
  · have hj' := (cylSq_false_ne ha).mp hj
    refine Eventually.of_forall fun R => ⟨⟨r, (cylSq_false_ne ha).mpr ?_⟩, 0, hε,
      (cylSq_false_ne ha).mpr ?_⟩
    · refine piece_congr neck_strip_wide (fun z hz => ?_) neck_shift_wide hj'
      rw [neckForm_mulForm, cut_smoothed hg hp ha true hz, one_smul]
    · refine piece_zero _ _ neck_strip_wide (fun z hz => ?_) neck_shift_wide
      rw [neckForm_mulForm, cut_smoothed hg hp ha true hz, sub_self, zero_smul]

/-- Cutting off near the nodes changes the form by little in the target norm. -/
theorem cut_energy (hg : g.Good) (hp : p ∈ g.D.Ω) {h : g.Form p} {r : ℝ}
    (hT : g.TargetSq p h r) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧ (∃ r', g.TargetSq p (mulForm (cut R) h) r') ∧
      ∃ s < ε, g.TargetSq p (h - mulForm (cut R) h) s := by
  obtain ⟨hpt, a, b, hcore, hneck, _⟩ := hT
  set δ' : ℝ := ε / (g.D.N + 1) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hev := (eventually_all.mpr fun j => neck_eventually hg hp j (hneck j) hδ0).and
    (eventually_ge_atTop (2 : ℝ))
  obtain ⟨R, hR, hR2⟩ := hev.exists
  choose b' hb' using fun j => (hR j).1
  choose s hs hs' using fun j => (hR j).2
  refine ⟨R, hR2, ⟨(∑ i, a i) + ∑ j, b' j, pointCond_mulForm _ hpt, a, b', ?_, hb', rfl⟩,
    (∑ _i : Fin g.c.m, (0 : ℝ)) + ∑ j, s j, ?_, ?_⟩
  · intro i
    refine Fibres.Insert.compactSq_congr (fun z hz => ?_) (hcore i)
    rw [coreForm_mulForm, cut_disk hg hp hz hR2, one_smul]
  · rw [Finset.sum_const_zero, zero_add]
    have h1 : ∑ j, s j ≤ ∑ _j : Fin g.D.N, δ' := Finset.sum_le_sum fun j _ => (hs j).le
    refine h1.trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ', ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [sub_mulForm]
    refine ⟨pointCond_mulForm _ hpt, fun _ => 0, s, ?_, hs', rfl⟩
    intro i
    refine Fibres.Insert.compactSq_congr (fun z hz => ?_) (compactSq_zero _)
    rw [coreForm_mulForm, cut_disk hg hp hz hR2, sub_self, zero_smul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense
end
