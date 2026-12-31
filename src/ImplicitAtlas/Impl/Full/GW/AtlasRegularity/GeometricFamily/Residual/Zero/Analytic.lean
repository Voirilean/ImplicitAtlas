import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev

/-!
Analytic lemmas for the residual estimate of the zero section of the geometric family
(Pardon, Lemma B.6.1): classical derivatives are weak jets, a sup bound for the weighted
norm, and smallness of all derivatives of a smooth family which vanishes at the zero parameter.
-/

noncomputable section

open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter MeasureTheory AN EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

/-- The classical jet of a componentwise smooth field. -/
def classicalJet {ι : Type*} (f : PlaneCoord → ι → ℝ) (w : List (Fin 2)) (y : PlaneCoord)
    (i : ι) : ℝ :=
  dirDerivWord w (fun x => f x i) y

theorem hasCovJet_classical {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ι → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => f y i) U) (k : ℕ) :
    HasCovJet U 0 k f (classicalJet f) := by
  have h : ∀ w : List (Fin 2), chartWeakCovWord U 0 w f (classicalJet f w) := by
    intro w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons d w ih =>
      refine ⟨classicalJet f w, ih, ?_⟩
      rw [chartWeakCovDeriv_zero_iff]
      intro i
      have hsm : ContDiffOn ℝ 1 (fun y => classicalJet f w y i) U :=
        (contDiffOn_dirDerivWord hU (hf i) w).of_le (by exact_mod_cast le_top)
      exact chartWeakDeriv_of_contDiffOn hU hsm d
  exact fun w _ => h w

/-- The combinatorial constant in the sup bound of a jet. -/
def jetConst (ι : Type*) [Fintype ι] (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j * (Fintype.card ι : ℝ)

theorem jetConst_nonneg (ι : Type*) [Fintype ι] (k : ℕ) : 0 ≤ jetConst ι k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)

theorem frameNormSq_le {ι : Type*} [Fintype ι] {v : ι → ℝ} {B : ℝ} (h : ∀ i, |v i| ≤ B) :
    frameNormSq v ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
  unfold frameNormSq
  have hi : ∀ i ∈ Finset.univ, (v i) ^ 2 ≤ B ^ 2 := by
    intro i _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have := Finset.sum_le_card_nsmul Finset.univ _ _ hi
  simpa [nsmul_eq_mul] using this

/-- A sup bound, supported on `T`, for the classical jet bounds the weighted norm. -/
theorem weighted_le {ι : Type*} [Fintype ι] {U S T : Set PlaneCoord} (hU : IsOpen U)
    (hae : ∀ {P : PlaneCoord → Prop}, (∀ᵐ y ∂(volume.restrict U), P y) →
      ∀ᵐ y ∂(volume.restrict S), P y)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (fun y => f y i) U)
    {G : List (Fin 2) → PlaneCoord → ι → ℝ} (hG : HasCovJet U 0 k f G)
    {δ : ℝ} {dist : PlaneCoord → ℝ} {v : ℝ}
    (hW : HasWeightedNormSq (volume.restrict S) k δ dist 0 (pieceJets 0 f G) v)
    {M E : ℝ} (hT : MeasurableSet T)
    (hb : ∀ y ∈ U, ∀ w : List (Fin 2), w.length ≤ k → ∀ i,
      |classicalJet f w y i| ≤ T.indicator (fun _ => M) y)
    (hd : ∀ y ∈ T ∩ U, Real.exp (2 * δ * dist y) ≤ E)
    (hvol : volume (T ∩ S) ≠ ⊤) :
    v ≤ jetConst ι k * M ^ 2 * E * (volume (T ∩ S)).toReal := by
  have hcl := hasCovJet_classical hU hf k
  have huniq : ∀ᵐ y ∂(volume.restrict U), ∀ j ∈ Finset.range (k + 1),
      ∀ w : Fin j → Fin 2, G (List.ofFn w) y = classicalJet f (List.ofFn w) y := by
    rw [eventually_all_finset]
    intro j hj
    rw [eventually_all]
    intro w
    have hlen : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact HasCovJet.ae_unique hU EventuallyEq.rfl hG hcl _ hlen
  have hmem : ∀ᵐ y ∂(volume.restrict U), y ∈ U := ae_restrict_mem hU.measurableSet
  have hbound : ∀ᵐ y ∂(volume.restrict S),
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
          Real.exp (2 * δ * dist y) ≤
        T.indicator (fun _ => jetConst ι k * M ^ 2 * E) y := by
    filter_upwards [hae huniq, hae hmem] with y hy hyU
    have hterm : ∀ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2 ≤
        ((2 : ℝ) ^ j * (Fintype.card ι : ℝ)) * (T.indicator (fun _ => M) y) ^ 2 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      cases j with
      | zero =>
        have h0 : (pieceJets 0 f G y 0) ^ 2 = frameNormSq (f y) := by
          simp only [pieceJets, sub_zero]
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h0, pow_zero, one_mul]
        exact frameNormSq_le fun i => hb y hyU [] (Nat.zero_le _) i
      | succ j =>
        have h1 : (pieceJets 0 f G y (j + 1)) ^ 2 = covTensorNormSq G (j + 1) y := by
          simp only [pieceJets]
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h1]
        unfold covTensorNormSq
        have hw : ∀ w ∈ (Finset.univ : Finset (Fin (j + 1) → Fin 2)),
            frameNormSq (G (List.ofFn w) y) ≤
              (Fintype.card ι : ℝ) * (T.indicator (fun _ => M) y) ^ 2 := by
          intro w _
          rw [hy (j + 1) hj w]
          exact frameNormSq_le fun i =>
            hb y hyU (List.ofFn w) (by rw [List.length_ofFn]; exact hjk) i
        have := Finset.sum_le_card_nsmul _ _ _ hw
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul] at this
        refine this.trans (le_of_eq ?_)
        push_cast
        ring
    have hsum : (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) ≤
        jetConst ι k * (T.indicator (fun _ => M) y) ^ 2 := by
      unfold jetConst
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT]
      rw [indicator_of_mem hyT] at hsum
      exact mul_le_mul hsum (hd y ⟨hyT, hyU⟩) (Real.exp_pos _).le
        (mul_nonneg (jetConst_nonneg ι k) (sq_nonneg _))
    · rw [indicator_of_not_mem hyT]
      rw [indicator_of_not_mem hyT] at hsum
      have h0 : (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) = 0 :=
        le_antisymm (by simpa using hsum) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [h0, zero_mul]
  have hint : Integrable (T.indicator (fun _ => jetConst ι k * M ^ 2 * E))
      (volume.restrict S) := by
    rw [integrable_indicator_iff hT]
    have : IsFiniteMeasure ((volume.restrict S).restrict T) := by
      rw [Measure.restrict_restrict hT]
      exact ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hvol⟩
    exact integrable_const _
  have hle := integral_mono_ae hW.1 hint hbound
  rw [hW.2, zero_add]
  unfold weightedIntegral
  refine hle.trans (le_of_eq ?_)
  rw [integral_indicator_const _ hT, Measure.restrict_apply hT, smul_eq_mul, mul_comm]

/-! ### Smoothness in the parameter -/

theorem dirDerivWord_eqOn {V : Set PlaneCoord} (hV : IsOpen V) {f g : PlaneCoord → ℝ}
    (h : EqOn f g V) : ∀ w : List (Fin 2), EqOn (dirDerivWord w f) (dirDerivWord w g) V
  | [] => h
  | d :: w => fun x hx => by
    have he : dirDerivWord w f =ᶠ[𝓝 x] dirDerivWord w g :=
      (dirDerivWord_eqOn hV h w).eventuallyEq_of_mem (hV.mem_nhds hx)
    change fderiv ℝ (dirDerivWord w f) x (planeDir d) =
      fderiv ℝ (dirDerivWord w g) x (planeDir d)
    rw [he.fderiv_eq]

theorem dirDerivWord_zero_of_eqOn {V : Set PlaneCoord} (hV : IsOpen V) {f : PlaneCoord → ℝ}
    (h : ∀ x ∈ V, f x = 0) (w : List (Fin 2)) : ∀ x ∈ V, dirDerivWord w f x = 0 := by
  intro x hx
  rw [dirDerivWord_eqOn hV (g := fun _ => 0) h w hx]
  clear hx h
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    change fderiv ℝ (dirDerivWord w fun _ => 0) x (planeDir d) = 0
    have : (dirDerivWord w fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := funext fun y => ih y
    rw [this, fderiv_const_apply]
    rfl

theorem dirDerivWord_comp_sub (c : PlaneCoord) (f : PlaneCoord → ℝ) :
    ∀ w : List (Fin 2), dirDerivWord w (fun x => f (x - c)) =
      fun x => dirDerivWord w f (x - c)
  | [] => rfl
  | d :: w => by
    funext x
    change fderiv ℝ (dirDerivWord w fun x => f (x - c)) x (planeDir d) =
      fderiv ℝ (dirDerivWord w f) (x - c) (planeDir d)
    rw [dirDerivWord_comp_sub c f w]
    congr 1
    simp only [sub_eq_add_neg]
    exact fderiv_comp_add_right (-c)

/-- The finitely many words of length at most `k`. -/
def words (k : ℕ) : Finset (List (Fin 2)) :=
  (Finset.range (k + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin 2)).image List.ofFn

theorem mem_words {k : ℕ} {w : List (Fin 2)} (h : w.length ≤ k) : w ∈ words k := by
  unfold words
  rw [Finset.mem_biUnion]
  refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
  rw [Finset.mem_image]
  exact ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

section Param

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Derivatives in the plane variable of a smooth family are smooth in both variables. -/
theorem contDiffOn_dirDerivWord_param {Ω : Set (P × PlaneCoord)} (hΩ : IsOpen Ω)
    {Q : P × PlaneCoord → ℝ} (hQ : ContDiffOn ℝ ∞ Q Ω) :
    ∀ w : List (Fin 2),
      ContDiffOn ℝ ∞ (fun t : P × PlaneCoord => dirDerivWord w (fun z => Q (t.1, z)) t.2) Ω
  | [] => hQ
  | d :: w => by
    have hw := contDiffOn_dirDerivWord_param hΩ hQ w
    have hfd := (hw.fderivWithin hΩ.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : P), planeDir d)))
    refine hfd.congr fun t ht => ?_
    have hdiff : DifferentiableAt ℝ
        (fun t : P × PlaneCoord => dirDerivWord w (fun z => Q (t.1, z)) t.2) t :=
      (hw.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by exact_mod_cast le_top)
    have hinr : HasFDerivAt (fun z : PlaneCoord => (t.1, z))
        ((0 : PlaneCoord →L[ℝ] P).prod (ContinuousLinearMap.id ℝ PlaneCoord)) t.2 :=
      (hasFDerivAt_const t.1 t.2).prod (hasFDerivAt_id t.2)
    have hcomp := hdiff.hasFDerivAt.comp (g := fun t : P × PlaneCoord =>
      dirDerivWord w (fun z => Q (t.1, z)) t.2) t.2 hinr
    change fderiv ℝ (dirDerivWord w fun z => Q (t.1, z)) t.2 (planeDir d) = _
    have heq : fderiv ℝ (dirDerivWord w fun z => Q (t.1, z)) t.2 =
        (fderiv ℝ (fun t : P × PlaneCoord => dirDerivWord w (fun z => Q (t.1, z)) t.2) t).comp
          ((0 : PlaneCoord →L[ℝ] P).prod (ContinuousLinearMap.id ℝ PlaneCoord)) :=
      hcomp.fderiv
    rw [heq, fderivWithin_of_isOpen hΩ ht]
    rfl

/-- All derivatives of a smooth family vanishing at the zero parameter are `O(‖p‖)`. -/
theorem smallness [FiniteDimensional ℝ P] {Ω : Set (P × PlaneCoord)} (hΩ : IsOpen Ω)
    {Q : P × PlaneCoord → ℝ} (hQ : ContDiffOn ℝ ∞ Q Ω) {K W : Set PlaneCoord}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (h0 : ∀ z ∈ W, ((0 : P), z) ∈ Ω)
    (hz : ∀ z ∈ W, Q (0, z) = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : P), ∀ z ∈ K, ∀ w : List (Fin 2), w.length ≤ k →
      |dirDerivWord w (fun x => Q (p, x)) z| ≤ C * ‖p‖ := by
  haveI : ProperSpace P := FiniteDimensional.proper ℝ P
  have hsub : ({(0 : P)} : Set P) ×ˢ K ⊆ Ω := by
    rintro ⟨p, z⟩ ⟨hp, hzK⟩
    rw [mem_singleton_iff] at hp
    subst hp
    exact h0 z (hKW hzK)
  obtain ⟨u, v, hu, _, h0u, hKv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : P))) hK hΩ hsub
  obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (h0u (mem_singleton _)))
  set B := Metric.closedBall (0 : P) r with hB
  have hBK : B ×ˢ K ⊆ Ω := fun t ht => huv ⟨hru ht.1, hKv ht.2⟩
  have hBKc : IsCompact (B ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have h0B : (0 : P) ∈ B := Metric.mem_closedBall_self hr.le
  have hword : ∀ w : List (Fin 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ B, ∀ z ∈ K,
      |dirDerivWord w (fun x => Q (p, x)) z| ≤ M * ‖p‖ := by
    intro w
    set H : P × PlaneCoord → ℝ := fun t => dirDerivWord w (fun x => Q (t.1, x)) t.2 with hH
    have hHs : ContDiffOn ℝ ∞ H Ω := contDiffOn_dirDerivWord_param hΩ hQ w
    have hcont : ContinuousOn (fun t => ‖fderiv ℝ H t‖) (B ×ˢ K) :=
      ((hHs.continuousOn_fderiv_of_isOpen hΩ (by exact_mod_cast le_top)).mono hBK).norm
    obtain ⟨M, hM⟩ := hBKc.bddAbove_image hcont
    refine ⟨max M 0, le_max_right _ _, fun p hp z hzK => ?_⟩
    have hconv : Convex ℝ (B ×ˢ ({z} : Set PlaneCoord)) :=
      (convex_closedBall _ _).prod (convex_singleton z)
    have hsegK : B ×ˢ ({z} : Set PlaneCoord) ⊆ B ×ˢ K :=
      prod_mono Subset.rfl (singleton_subset_iff.mpr hzK)
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := H)
      (C := max M 0)
      (fun t ht => (hHs.contDiffAt (hΩ.mem_nhds (hBK (hsegK ht)))).differentiableAt
        (by exact_mod_cast le_top))
      (fun t ht => le_trans (hM (mem_image_of_mem _ (hsegK ht))) (le_max_left _ _))
      (x := ((0 : P), z)) (y := (p, z)) ⟨h0B, rfl⟩ ⟨hp, rfl⟩
    have hH0 : H (0, z) = 0 :=
      dirDerivWord_zero_of_eqOn hW hz w z (hKW hzK)
    have hnorm : ‖((p, z) : P × PlaneCoord) - (0, z)‖ = ‖p‖ := by
      simp [Prod.norm_def]
    rw [hH0, sub_zero, hnorm] at hmvt
    exact hmvt
  choose M hM0 hM using hword
  refine ⟨∑ w ∈ words k, M w, Finset.sum_nonneg fun w _ => hM0 w, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : P) hr] with p hp z hzK w hw
  refine (hM w p hp z hzK).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (fun w _ => hM0 w) (mem_words hw)

end Param

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
