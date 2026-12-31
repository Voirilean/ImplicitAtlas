import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Unique

/-!
# Weighted norms from exponentially decaying pointwise bounds

If a smooth field on a neck or an end differs from its constant mode by `ε e^{-δ' d}` together with
its derivatives, then its weighted norm with a weight `δ < δ'` is `O(ε²)`, uniformly in the length
of the neck.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D D_nil D_cons contDiffOn_D norm_D_ofFn_le)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

def unitBox : Set PlaneCoord := {y | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc (0:ℝ) 1}

theorem unitBox_finite : volume unitBox < ⊤ := by
  have h : unitBox ⊆ closedBall (0 : PlaneCoord) 2 := by
    intro y hy
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    nlinarith
  exact (measure_mono h).trans_lt measure_closedBall_lt_top

theorem coord_planeDir_one :
    (planeDir 1 : PlaneCoord) 1 = 1 ∧ (planeDir 1 : PlaneCoord) 0 = 0 := by
  simp [planeDir]

theorem slab_volume (c : ℝ) :
    volume {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc c (c+1)} = volume unitBox := by
  have e : {y : PlaneCoord | y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc c (c+1)} =
      (fun y => y + (-(c • planeDir 1))) ⁻¹' unitBox := by
    ext y
    have h0 : (y + (-(c • planeDir 1)) : PlaneCoord) 0 = y 0 := by
      show y 0 + -(c * (planeDir 1 : PlaneCoord) 0) = y 0
      rw [coord_planeDir_one.2, mul_zero, neg_zero, add_zero]
    have h1 : (y + (-(c • planeDir 1)) : PlaneCoord) 1 = y 1 - c := by
      show y 1 + -(c * (planeDir 1 : PlaneCoord) 1) = y 1 - c
      rw [coord_planeDir_one.1, mul_one, ← sub_eq_add_neg]
    show (y 0 ∈ Ico (0:ℝ) 1 ∧ y 1 ∈ Icc c (c+1)) ↔
      ((y + (-(c • planeDir 1)) : PlaneCoord) 0 ∈ Ico (0:ℝ) 1 ∧
        (y + (-(c • planeDir 1)) : PlaneCoord) 1 ∈ Icc (0:ℝ) 1)
    rw [h0, h1]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h2, by linarith, by linarith⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h2, by linarith, by linarith⟩
  rw [e, measure_preimage_add_right]

theorem lintegral_exp_le {κ : ℝ} (hκ : 0 < κ) {A : Set PlaneCoord} (hA : MeasurableSet A)
    (hA0 : ∀ y ∈ A, y 0 ∈ Ico (0:ℝ) 1) {t : PlaneCoord → ℝ} (htm : Measurable t)
    (ht : ∀ y ∈ A, 0 ≤ t y) (t0 : ℕ → ℝ)
    (hband : ∀ y ∈ A, ∀ j : ℕ, (j:ℝ) ≤ t y → t y ≤ j+1 → y 1 ∈ Icc (t0 j) (t0 j + 1)) :
    ∫⁻ y in A, ENNReal.ofReal (Real.exp (-(2*κ) * t y)) ≤
      volume unitBox * (1 - ENNReal.ofReal (Real.exp (-(2*κ))))⁻¹ := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set PlaneCoord,
      B = fun j : ℕ => A ∩ {y | (j:ℝ) ≤ t y ∧ t y < j+1} := ⟨_, rfl⟩
  have hsub : A ⊆ ⋃ j, B j := by
    intro y hy
    refine mem_iUnion.2 ⟨⌊t y⌋₊, ?_⟩
    rw [hBdef]
    exact ⟨hy, Nat.floor_le (ht y hy), Nat.lt_floor_add_one _⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  have hB : ∀ j, ∫⁻ y in B j, ENNReal.ofReal (Real.exp (-(2*κ) * t y)) ≤
      volume unitBox * ENNReal.ofReal (Real.exp (-(2*κ))) ^ j := by
    intro j
    have hBm : MeasurableSet (B j) := by
      rw [hBdef]
      exact hA.inter ((measurableSet_le measurable_const htm).inter
        (measurableSet_lt htm measurable_const))
    have hBj : ∀ y ∈ B j, y ∈ A ∧ (j:ℝ) ≤ t y ∧ t y < j+1 := by
      rw [hBdef]
      exact fun y hy => hy
    have h1 : ∫⁻ y in B j, ENNReal.ofReal (Real.exp (-(2*κ) * t y)) ≤
        ∫⁻ _y in B j, ENNReal.ofReal (Real.exp (-(2*κ))) ^ j := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem hBm fun y hy => ?_)
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := (hBj y hy).2.1
      nlinarith
    refine h1.trans ?_
    rw [setLIntegral_const, mul_comm]
    refine mul_le_mul_right' ?_ _
    rw [← slab_volume (t0 j)]
    exact measure_mono fun y hy =>
      ⟨hA0 y (hBj y hy).1, hband y (hBj y hy).1 j (hBj y hy).2.1 (hBj y hy).2.2.le⟩
  refine (ENNReal.tsum_le_tsum hB).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem geom_finite {κ : ℝ} (hκ : 0 < κ) :
    volume unitBox * (1 - ENNReal.ofReal (Real.exp (-(2*κ))))⁻¹ < ⊤ := by
  refine ENNReal.mul_lt_top unitBox_finite (ENNReal.inv_lt_top.2 ?_)
  rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  linarith

theorem continuous_coord (i : Fin 2) : Continuous fun y : PlaneCoord => y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem measurableSet_period (r : CylinderRegion) : MeasurableSet r.period := by
  have h0 : Measurable fun y : PlaneCoord => y 0 := (continuous_coord 0).measurable
  have h1 : Measurable fun y : PlaneCoord => y 1 := (continuous_coord 1).measurable
  cases r with
  | positive a =>
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
  | negative b =>
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le h1 measurable_const))
  | finite a b =>
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter
        ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))

theorem continuous_distance (r : CylinderRegion) : Continuous r.distance := by
  have hc := continuous_coord 1
  cases r with
  | positive a => exact hc.sub continuous_const
  | negative b => exact continuous_const.sub hc
  | finite a b => exact (hc.sub continuous_const).min (continuous_const.sub hc)

theorem exp_period {κ : ℝ} (hκ : 0 < κ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ r : CylinderRegion, (∀ c, r ≠ .negative c) →
      ∫⁻ y in r.period, ENNReal.ofReal (Real.exp (-(2*κ) * r.distance y)) ≤ ENNReal.ofReal M := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞,
      V = volume unitBox * (1 - ENNReal.ofReal (Real.exp (-(2*κ))))⁻¹ := ⟨_, rfl⟩
  have hVt : V < ⊤ := hV ▸ geom_finite hκ
  have hV2 : V + V ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hVt.ne, hVt.ne⟩
  refine ⟨(V+V).toReal, ENNReal.toReal_nonneg, fun r hr => ?_⟩
  rw [ENNReal.ofReal_toReal hV2]
  have hc : Measurable fun y : PlaneCoord => y 1 := (continuous_coord 1).measurable
  cases r with
  | positive a =>
    refine le_trans ?_ (le_self_add : V ≤ V + V)
    rw [hV]
    refine lintegral_exp_le hκ (measurableSet_period _) (fun y hy => ⟨hy.1, hy.2.1⟩)
      (t := fun y => y 1 - a) (hc.sub_const a) (fun y hy => sub_nonneg.2 hy.2.2)
      (fun j => a + j) ?_
    intro y _ j h1 h2
    dsimp only at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  | negative b => exact absurd rfl (hr b)
  | finite a b =>
    have h1 := lintegral_exp_le hκ (measurableSet_period (.finite a b))
      (fun y hy => ⟨hy.1, hy.2.1⟩) (t := fun y => y 1 - a) (hc.sub_const a)
      (fun y hy => sub_nonneg.2 hy.2.2.1) (fun j => a + j)
      (fun y _ j h1 h2 => by
        dsimp only at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩)
    have h2 := lintegral_exp_le hκ (measurableSet_period (.finite a b))
      (fun y hy => ⟨hy.1, hy.2.1⟩) (t := fun y => b - y 1) (measurable_const.sub hc)
      (fun y hy => sub_nonneg.2 hy.2.2.2) (fun j => b - j - 1)
      (fun y _ j h1 h2 => by
        dsimp only at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩)
    rw [← hV] at h1 h2
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← lintegral_add_left ((((hc.sub_const a).const_mul _).exp).ennreal_ofReal)]
    refine lintegral_mono fun y => ?_
    show ENNReal.ofReal (Real.exp (-(2*κ) * min (y 1 - a) (b - y 1))) ≤
      ENNReal.ofReal (Real.exp (-(2*κ) * (y 1 - a))) +
        ENNReal.ofReal (Real.exp (-(2*κ) * (b - y 1)))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (y 1 - a) (b - y 1) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem word_cov {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ι → ℝ} (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin 2)) :
    chartWeakCovWord U (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) w f (D w f) := by
  induction w with
  | nil =>
    show f =ᵐ[volume.restrict U] D [] f
    exact Filter.EventuallyEq.of_eq (by rw [D_nil])
  | cons d w ih =>
    refine ⟨D w f, ih, fun x i => fderiv ℝ (fun y => D w f y i) x (planeDir d), ?_, ?_⟩
    · intro i
      have h1 : ContDiffOn ℝ ∞ (D w f) U := contDiffOn_D hU hf w
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.chartWeakDeriv_of_contDiffOn
        hU ((contDiffOn_pi.1 h1 i).of_le (by exact_mod_cast le_top)) d
    · refine (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have hd : DifferentiableAt ℝ (D w f) x :=
        ((contDiffOn_D hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by exact_mod_cast le_top)
      funext i
      have h2 : fderiv ℝ (fun y => D w f y i) x =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
            (fderiv ℝ (D w f) x) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp x
          hd.hasFDerivAt).fderiv
      simp [D_cons, h2, Matrix.zero_mulVec]

theorem D_sub_const {ι : Type*} [Fintype ι] (f : PlaneCoord → ι → ℝ) (c : ι → ℝ) :
    ∀ w : List (Fin 2), w ≠ [] → D w (fun z => f z - c) = D w f
  | [], h => absurd rfl h
  | [i], _ => by
      funext x
      rw [D_cons, D_cons, D_nil, D_nil, fderiv_sub_const]
  | i :: j :: w, _ => by
      funext x
      rw [D_cons, D_cons, D_sub_const f c (j :: w) (List.cons_ne_nil _ _)]

theorem frame_le {ι : Type*} [Fintype ι] {u : ι → ℝ} {B : ℝ} (h : ‖u‖ ≤ B) :
    frameNormSq u ≤ Fintype.card ι * B^2 := by
  calc frameNormSq u = ∑ i, (u i)^2 := rfl
    _ ≤ ∑ _i : ι, B^2 := Finset.sum_le_sum fun i _ => by
        have h' := (norm_le_pi_norm u i).trans h
        rw [Real.norm_eq_abs] at h'
        exact sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2
    _ = Fintype.card ι * B^2 := by simp

theorem jets_bound {ι : Type*} [Fintype ι] (k : ℕ) {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ι → ℝ} (hf : ContDiffOn ℝ ∞ f U) {c : ι → ℝ} {y : PlaneCoord} (hy : y ∈ U)
    {B : ℝ} (hb : ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun z => f z - c) y‖ ≤ B) :
    (∑ j ∈ Finset.range (k+1), (pieceJets c f (fun w => D w f) y j)^2) ≤
      ((k+1 : ℝ) * (2^k * Fintype.card ι)) * B^2 := by
  have hg : ContDiffOn ℝ ∞ (fun z => f z - c) U := hf.sub contDiffOn_const
  have hj : ∀ j ∈ Finset.range (k+1), (pieceJets c f (fun w => D w f) y j)^2 ≤
      2^k * Fintype.card ι * B^2 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
    have hc0 : (0:ℝ) ≤ Fintype.card ι * B^2 := by positivity
    cases j with
    | zero =>
      show (Real.sqrt (frameNormSq (f y - c)))^2 ≤ _
      have hnn : 0 ≤ frameNormSq (f y - c) := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.sq_sqrt hnn]
      have h0 : ‖f y - c‖ ≤ B := by
        have := hb 0 (Nat.zero_le _)
        rwa [norm_iteratedFDeriv_zero] at this
      refine (frame_le h0).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 h2k) hc0]
    | succ j =>
      show (Real.sqrt (covTensorNormSq (fun w => D w f) (j+1) y))^2 ≤ _
      have hnn : 0 ≤ covTensorNormSq (fun w => D w f) (j+1) y :=
        Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.sq_sqrt hnn]
      have h1 : covTensorNormSq (fun w => D w f) (j+1) y ≤
          2^(j+1) * (Fintype.card ι * B^2) := by
        calc covTensorNormSq (fun w => D w f) (j+1) y
            = ∑ w : Fin (j+1) → Fin 2, frameNormSq (D (List.ofFn w) f y) := rfl
          _ ≤ ∑ _w : Fin (j+1) → Fin 2, (Fintype.card ι * B^2 : ℝ) := by
              refine Finset.sum_le_sum fun w _ => frame_le ?_
              have hne : List.ofFn w ≠ [] := by
                intro h
                have h' := congrArg List.length h
                rw [List.length_ofFn, List.length_nil] at h'
                exact Nat.succ_ne_zero _ h'
              rw [← D_sub_const f c _ hne]
              exact (norm_D_ofFn_le hU hg w hy).trans (hb _ hjk)
          _ = 2^(j+1) * (Fintype.card ι * B^2) := by simp
      refine h1.trans ?_
      have hpow : (2:ℝ)^(j+1) ≤ 2^k := pow_le_pow_right₀ one_le_two hjk
      calc (2:ℝ)^(j+1) * (Fintype.card ι * B^2) ≤ 2^k * (Fintype.card ι * B^2) :=
            mul_le_mul_of_nonneg_right hpow hc0
        _ = 2^k * Fintype.card ι * B^2 := by ring
  calc (∑ j ∈ Finset.range (k+1), (pieceJets c f (fun w => D w f) y j)^2)
      ≤ ∑ _j ∈ Finset.range (k+1), (2^k * Fintype.card ι * B^2 : ℝ) := Finset.sum_le_sum hj
    _ = ((k+1 : ℝ) * (2^k * Fintype.card ι)) * B^2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem piece_bound {ι : Type*} [Fintype ι] (k : ℕ) {δ δ' : ℝ} (h : δ < δ') : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (r : CylinderRegion), (∀ c, r ≠ .negative c) → ∀ (f : PlaneCoord → ι → ℝ) (c : ι → ℝ) (ε : ℝ),
      0 ≤ ε → ContDiffOn ℝ ∞ f r.strip → ‖c‖ ≤ ε →
      (∀ m ≤ k, ∀ y ∈ r.strip,
        ‖iteratedFDeriv ℝ m (fun z => f z - c) y‖ ≤ ε * Real.exp (-δ' * r.distance y)) →
      ∃ s ≤ M * ε^2,
        HasPieceNormSq r (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k δ c f s := by
  have hκ : 0 < δ' - δ := sub_pos.2 h
  obtain ⟨M0, hM0, hM⟩ := exp_period hκ
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (k+1 : ℝ) * (2^k * Fintype.card ι) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨Fintype.card ι + C * M0, add_nonneg (Nat.cast_nonneg _) (mul_nonneg hC0 hM0),
    fun r hr f c ε _ hf hc hb => ?_⟩
  have hopen := isOpen_regionStrip r
  have hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip :=
    ae_period_of_strip r (ae_restrict_mem hopen.measurableSet)
  obtain ⟨F, hF⟩ : ∃ F : PlaneCoord → ℝ,
      F = fun y => ∑ j ∈ Finset.range (k+1), (pieceJets c f (fun w => D w f) y j)^2 := ⟨_, rfl⟩
  have hFnn : ∀ y, 0 ≤ F y := by
    intro y
    rw [hF]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hFc : ContinuousOn F r.strip := by
    have hcf : ∀ u : PlaneCoord → ι → ℝ, ContinuousOn u r.strip →
        ContinuousOn (fun y => frameNormSq (u y)) r.strip := fun u hu =>
      continuousOn_finset_sum _ fun i _ => ((continuous_apply i).comp_continuousOn hu).pow 2
    rw [hF]
    refine continuousOn_finset_sum _ fun j _ => ContinuousOn.pow ?_ 2
    cases j with
    | zero => exact (hcf _ (hf.continuousOn.sub continuousOn_const)).sqrt
    | succ j =>
      exact (continuousOn_finset_sum _ fun w _ =>
        hcf _ (contDiffOn_D hopen hf (List.ofFn w)).continuousOn).sqrt
  have hmeas : AEStronglyMeasurable (fun y => F y * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
    have h1 : ContinuousOn (fun y => F y * Real.exp (2 * δ * r.distance y)) r.strip :=
      hFc.mul ((continuous_const.mul (continuous_distance r)).rexp.continuousOn)
    exact (h1.aestronglyMeasurable hopen.measurableSet).mono_measure
      (Measure.restrict_mono_ae ((ae_restrict_iff' (measurableSet_period r)).1 hae))
  have hbound : ∀ᵐ y ∂(volume.restrict r.period),
      F y * Real.exp (2 * δ * r.distance y) ≤
        C * ε^2 * Real.exp (-(2*(δ'-δ)) * r.distance y) := by
    filter_upwards [hae] with y hy
    have h1 : F y ≤ C * (ε * Real.exp (-δ' * r.distance y))^2 := by
      rw [hF, hC]
      exact jets_bound k hopen hf hy (fun m hm => hb m hm y hy)
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    have e : (Real.exp (-δ' * r.distance y))^2 * Real.exp (2 * δ * r.distance y) =
        Real.exp (-(2*(δ'-δ)) * r.distance y) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← e]
    ring
  have hm : Measurable fun y => Real.exp (-(2*(δ'-δ)) * r.distance y) :=
    ((continuous_distance r).measurable.const_mul _).exp
  have hint : Integrable (fun y => Real.exp (-(2*(δ'-δ)) * r.distance y))
      (volume.restrict r.period) :=
    ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le)).2
        ((hM r hr).trans_lt ENNReal.ofReal_lt_top)⟩
  have hle : ∫ y in r.period, Real.exp (-(2*(δ'-δ)) * r.distance y) ≤ M0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hM r hr)
  have hFi : Integrable (fun y => F y * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
    refine (hint.const_mul (C * ε^2)).mono' hmeas (hbound.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hFnn y) (Real.exp_pos _).le)]
    exact hy
  have hI : ∫ y in r.period, F y * Real.exp (2 * δ * r.distance y) ≤ C * ε^2 * M0 := by
    refine (integral_mono_ae hFi (hint.const_mul (C * ε^2)) hbound).trans ?_
    rw [integral_mul_left]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hC0 (sq_nonneg _))
  refine ⟨frameNormSq c + ∫ y in r.period, F y * Real.exp (2 * δ * r.distance y), ?_,
    fun w => D w f, fun w _ => word_cov hopen hf w, ?_, ?_⟩
  · refine (add_le_add (frame_le hc) hI).trans_eq ?_
    ring
  · rw [hF] at hFi
    exact hFi
  · rw [hF]
    rfl

theorem cylSq_small {ι : Type} [Fintype ι] (k : ℕ) {δ δ' : ℝ} (hδ : 0 ≤ δ) (h : δ < δ') {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ (a : ℂ) (f : Bool → PlaneCoord → ι → ℝ) (v : ι → ℝ),
      (a ≠ 0 → 0 < length a ∧ ContinuousOn (f true) {y | valid a (y 1)} ∧
        ContDiffOn ℝ ∞ (f true) (CylinderRegion.finite 0 (6 * length a)).strip ∧
        (∀ y ∈ (CylinderRegion.finite 0 (6 * length a)).strip,
          f true (y + planeDir 0) = f true y) ∧
        ∃ c : ι → ℝ, c = (∫ t in Ioc (0:ℝ) 1, f true !₂[t, 3 * length a]) ∧ ‖c‖ ≤ ε ∧
          ∀ m ≤ k, ∀ y ∈ (CylinderRegion.finite 0 (6 * length a)).strip,
            ‖iteratedFDeriv ℝ m (fun z => f true z - c) y‖ ≤
              ε * Real.exp (-δ' * (CylinderRegion.finite 0 (6 * length a)).distance y)) →
      (a = 0 → ‖v‖ ≤ ε ∧ ∀ b, ContinuousOn (f b) {y | 0 ≤ y 1} ∧
        ContDiffOn ℝ ∞ (f b) (CylinderRegion.positive 0).strip ∧
        (∀ y ∈ (CylinderRegion.positive 0).strip, f b (y + planeDir 0) = f b y) ∧
        ∀ m ≤ k, ∀ y ∈ (CylinderRegion.positive 0).strip,
          ‖iteratedFDeriv ℝ m (fun z => f b z - v) y‖ ≤ ε * Real.exp (-δ' * y 1)) →
      ∃ r ≤ η, CylSq true k δ a f v r := by
  obtain ⟨M, hM0, hM⟩ := piece_bound (ι := ι) k h
  have hden : 0 < 2 * M + 1 := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.sqrt (η / (2 * M + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact Real.sqrt_pos.2 (div_pos hη hden)
  have hε2 : ε^2 = η / (2 * M + 1) := by rw [hε]; exact Real.sq_sqrt (div_pos hη hden).le
  have hMε : 2 * (M * ε^2) ≤ η := by
    rw [hε2, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  refine ⟨ε, hε0, fun a f v hne hzero => ?_⟩
  by_cases ha : a = 0
  · obtain ⟨hv, hf⟩ := hzero ha
    have hδ' : 0 < δ' := lt_of_le_of_lt hδ h
    have hpiece : ∀ b, ∃ s ≤ M * ε^2,
        ContinuousOn (f b) {y | valid a (y 1)} ∧
        IsPeriodicIn PieceKind.bubbleEnd.region (f b) ∧
        PieceKind.bubbleEnd.IsConstant (f b) v ∧
        HasPieceNormSq PieceKind.bubbleEnd.region
          (0 : PlaneCoord → Fin 2 → Matrix ι ι ℝ) k δ v (f b) s := by
      intro b
      obtain ⟨hc, hs, hp, hb⟩ := hf b
      have hdist : ∀ y : PlaneCoord, (CylinderRegion.positive 0).distance y = y 1 :=
        fun y => sub_zero _
      obtain ⟨s, hs1, hs2⟩ := hM (CylinderRegion.positive 0) (fun c => by simp) (f b) v ε
        hε0.le hs hv (fun m hm y hy => by rw [hdist]; exact hb m hm y hy)
      refine ⟨s, hs1, hc.mono fun y hy => hy.1,
        ae_restrict_of_forall_mem (isOpen_regionStrip _).measurableSet hp, ?_, hs2⟩
      intro e he
      have ht : Tendsto (fun x : ℝ => ε * Real.exp (-(δ' * x))) atTop (𝓝 (ε * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ')).const_mul ε
      rw [mul_zero] at ht
      obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
      refine ⟨R, fun y hy0 hyR => ?_⟩
      have h0 := hb 0 (Nat.zero_le _) y hy0
      rw [norm_iteratedFDeriv_zero, neg_mul] at h0
      exact h0.trans_lt (hR _ hyR)
    obtain ⟨x, hx, hx'⟩ := hpiece true
    obtain ⟨z, hz, hz'⟩ := hpiece false
    refine ⟨x + z, by linarith, ?_⟩
    simp only [CylSq, if_pos ha]
    exact ⟨x, z, hx', hz', rfl⟩
  · obtain ⟨hS, hc, hs, hp, c, hcdef, hcn, hb⟩ := hne ha
    obtain ⟨s, hs1, hs2⟩ := hM (CylinderRegion.finite 0 (6 * length a)) (fun c => by simp)
      (f true) c ε hε0.le hs hcn hb
    have hsη : s ≤ η := by
      have := mul_nonneg hM0 (sq_nonneg ε)
      linarith
    refine ⟨s, hsη, ?_⟩
    simp only [CylSq, if_neg ha, if_true]
    refine ⟨c, hc, ae_restrict_of_forall_mem (isOpen_regionStrip _).measurableSet hp,
      ⟨hS, ?_, hcdef⟩, hs2⟩
    have hline : Continuous fun t : ℝ => (!₂[t, 3 * length a] : PlaneCoord) := by
      refine (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    have hmaps : MapsTo (fun t : ℝ => (!₂[t, 3 * length a] : PlaneCoord)) (Icc 0 1)
        {y | valid a (y 1)} := by
      intro t _
      show 0 ≤ 3 * length a ∧ (a = 0 ∨ 3 * length a ≤ 6 * length a)
      exact ⟨by linarith, Or.inr (by linarith)⟩
    exact ((hc.comp hline.continuousOn hmaps).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
